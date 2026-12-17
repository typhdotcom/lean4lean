import Lean4Lean.Theory.Typing.Labelled.RelevelFree
import Lean4Lean.Theory.Typing.Labelled.ProjSpine

/-!
# Soundness of a sub-environment's derivations

`IsDefEqStrong.soundOn`: the derivations of an environment `E` below the model's are sound, given
`SoundOn E`, the fields of `LabelledSound` asked only at `E`'s constants, defining equations and
recorded blocks. The model's table may hold further constants; they are never reached, since the
induction follows `E`'s derivation, and `body_levels` holds of every table (`body_levels_of`).
`IsDefEqStrong.sound` is the case `E = LModel.env`.

The rule `extra` is given the soundness of its sides' and its type's own derivations. The
induction also carries the constructor spines its sides are (`CtorSF`), from which `projIota` and
`projEta` are proved (`projIota_soundEq`, `projEta_soundEq`).
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- The fields of `LabelledSound` at the constants, rules and blocks of `E`. A constant in the
table needs nothing: its clause types it (`soundTy_delta`), and its body's typing is asked only
by its defining equation, an `extra` rule. -/
structure SoundOn (E : VEnv) : Prop where
  le : E ≤ LModel.env
  ind_type : ∀ {s ci d t T} {ls : List VLevel}, E.constants s = some ci → IndSpec s d t T →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls)
  ctor_type : ∀ {cn ci d t T c} {ls : List VLevel}, E.constants cn = some ci →
    CtorSpec cn d t T c → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    c.type.instL ls = ctorPi d T c ls ∨
      SoundEq [] (c.type.instL ls) (ctorPi d T c ls) ∧ CodeAt [] (c.type.instL ls)
  extra : ∀ {df} {ls : List VLevel} {u : VLevel}, E.defeqs df → (∀ l ∈ ls, l.WF LModel.U) →
    ls.length = df.uvars → u.WF LModel.U → [] ⊢ df.type.instL ls : .sort u →
    Sound [] (df.type.instL ls) (df.type.instL ls) (.sort u) →
    Sound [] (df.lhs.instL ls) (df.lhs.instL ls) (df.type.instL ls) →
    Sound [] (df.rhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) →
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls)
  /-- The constructors of `E`'s blocks: specified, read by their own clause, and their telescopes
  pinned. -/
  ctor : ∀ {s d t T c}, E.inducts s = some (d, t) → d.types[t]? = some T → c ∈ T.ctors →
    CtorSpec c.name d t T c ∧ LModel.δ c.name = none ∧ LModel.env.inducts c.name = none ∧
    ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
      (ctorPi d T c ls).Pinned []

/-- `LabelledSound` is `SoundOn` the whole environment, given that its constructors are specified
and read by their own clause. -/
theorem LabelledSound.soundOn [LabelledSound]
    (hctor : ∀ {s d t T c}, LModel.env.inducts s = some (d, t) → d.types[t]? = some T →
      c ∈ T.ctors → CtorSpec c.name d t T c ∧ LModel.δ c.name = none ∧
        LModel.env.inducts c.name = none) : SoundOn LModel.env where
  le := .rfl
  ind_type _ hT hls hlen := LabelledSound.ind_type hT hls hlen
  ctor_type _ hc hls hlen := LabelledSound.ctor_type hc hls hlen
  extra hdf hls hlen hu hT ihT ihL ihR := by
    rcases LabelledSound.extra hdf hls hlen with hc | hc | h
    · exact hc.soundEq hls hlen ihL.pin ihR.pin ihR.ty
    · exact hc.soundEq hu hT ihT.ty ihL.ty ihR.ty
    · exact h
  ctor hs ht hc := by
    obtain ⟨hcs, hδ, hi⟩ := hctor hs ht hc
    refine ⟨hcs, hδ, hi, fun hls hlen => ?_⟩
    obtain ⟨_, hpi⟩ := ctorPi_typed hcs hls hlen
    exact (hpi.sound (Γ := []) trivial).pin

theorem _root_.Lean4Lean.VEnv.IsDefEqStrong.md {E : VEnv} (H : E.IsDefEqStrong LModel.U Γ t t' A)
    (hS : SoundOn E) : Γ ⊢ t ≡ t' : A := H.defeq.mono hS.le

/-- **A type former is semantically typed at its declared type**: each curried shape is
hereditarily typed at an approximant of its telescope (`indConst_named`), which the declared
type's semantic equation moves to the declared type. -/
theorem soundTy_indConst_of' {Δ Γ : List VExpr} {c : Name} {ls : List VLevel}
    {d t T} (hT : IndSpec c d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (hit : SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls))
    {cs : TShape} {dom fcs : List Nat → TShape} (D : IndData Δ c d T ls cs dom fcs)
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle₀ : m.LE Δ cs) :
    ∃ m' a, Interp Δ Γ (.const c ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (T.type.instL ls) σ ρ a ∧
      a.Slot Δ ((T.type.instL ls).subst σ) ((VExpr.const c ls).subst σ) m' := by
  have hΔ := hAdm.ctx
  obtain ⟨heqT, hcode⟩ := hit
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

theorem soundTy_indConst' {Γ : List VExpr} {c : Name} {ls : List VLevel}
    {ci : VConstant} {p} (hi : LModel.env.inducts c = some p)
    (hc : LModel.env.constants c = some ci)
    (hit : ∀ {d t T} {ls : List VLevel}, IndSpec c d t T → (∀ l ∈ ls, l.WF LModel.U) →
      ls.length = d.uvars → SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls)) :
    SoundTy Γ (.const c ls) (ci.type.instL ls) := by
  intro Δ σ ρ hAdm m hm
  cases hm with
  | bot => exact ⟨_, .bot, .bot, .refl TShape.WF.bot, .bot,
      TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩
  | const _ hi' => cases hi.symm.trans hi'
  | indConst hT hls hlen h4 h5 h6 h7 h8 h9 h10 =>
    cases hc.symm.trans hT.const
    exact soundTy_indConst_of' hT hls hlen (hit hT hls hlen) ⟨h4, h5, h6, h7, h8, h9⟩ hAdm h10
  | ctorConst _ _ hi' => cases hi.symm.trans hi'
  | recConst _ _ hi' => cases hi.symm.trans hi'
  | quotConst hq => cases (hq.inducts _ quot_mem).symm.trans hi
  | mkConst hq => cases (hq.inducts _ quotMk_mem).symm.trans hi
  | liftConst hq => cases (hq.inducts _ quotLift_mem).symm.trans hi

/-- **A constructor is semantically typed at its declared type**: its curried shape is
hereditarily typed at an approximant of its telescope (`ctorConst_named`), which
`LabelledSound.ctor_type` moves to the declared type. -/
theorem soundTy_ctorConst_of' {Δ Γ : List VExpr} {cn : Name} {ls : List VLevel}
    {d t T c} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars)
    (hct : c.type.instL ls = ctorPi d T c ls ∨
      SoundEq [] (c.type.instL ls) (ctorPi d T c ls) ∧ CodeAt [] (c.type.instL ls))
    {cs : TShape} {dom : List Nat → TShape}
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
  rcases hct with he | ⟨heqT, hcode⟩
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

theorem soundTy_ctorConst' {Γ : List VExpr} {c : Name} {ls : List VLevel}
    {ci : VConstant} (hδ : LModel.δ c = none) (hi : LModel.env.inducts c = none)
    (hc : LModel.env.constants c = some ci)
    (hct : ∀ {d t T c'} {ls : List VLevel}, CtorSpec c d t T c' → (∀ l ∈ ls, l.WF LModel.U) →
      ls.length = d.uvars → c'.type.instL ls = ctorPi d T c' ls ∨
        SoundEq [] (c'.type.instL ls) (ctorPi d T c' ls) ∧ CodeAt [] (c'.type.instL ls)) :
    SoundTy Γ (.const c ls) (ci.type.instL ls) := by
  intro Δ σ ρ hAdm m hm
  cases hm with
  | bot => exact ⟨_, .bot, .bot, .refl TShape.WF.bot, .bot,
      TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩
  | const hδ' => cases hδ.symm.trans hδ'
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst hcs hδ' hi' hls hlen hc₀ hw₀ hd hs hdc hsc hle =>
    cases hc.symm.trans hcs.1.const
    exact soundTy_ctorConst_of' hcs hδ' hi' hls hlen (hct hcs hls hlen) hc₀ hw₀ hd hs hdc hsc hAdm hle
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

theorem sound_const_on {E : VEnv} (hS : SoundOn E) {Γ : List VExpr} {c : Name}
    {ls ls' : List VLevel} {ci : VConstant} {u : VLevel} (hΓ : ⊢ Γ)
    (hcE : E.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (hlen : ls.length = ci.uvars) (heq : List.Forall₂ (· ≈ ·) ls ls')
    (_hT : [] ⊢ ci.type.instL ls : .sort u) :
    Sound Γ (.const c ls) (.const c ls') (ci.type.instL ls) := by
  have hc := hS.le.constants hcE
  have hlen' : ls'.length = ci.uvars := (Lean4Lean.List.Forall₂.length_eq heq).symm.trans hlen
  have hrel : ∀ {ls₁ ls₂ : List VLevel}, (∀ l ∈ ls₁, l.WF LModel.U) →
      (∀ l ∈ ls₂, l.WF LModel.U) → ls₁.length = ci.uvars → List.Forall₂ (· ≈ ·) ls₁ ls₂ →
      ∀ {Δ σ ρ m}, Adm Δ Γ σ ρ → Interp Δ Γ (.const c ls₁) σ ρ m →
        Interp Δ Γ (.const c ls₂) σ ρ m :=
    fun h1 h2 hl he _ _ _ _ hAdm h =>
      h.relevel' hAdm.ctx hΓ hΓ (.id hΓ) (fun _ _ hl => ⟨_, hl⟩)
        hAdm.stage (.constDF hc h1 h1 hl (forall₂_equiv_refl _)) (.const h1 h2 he)
  match hi : LModel.env.inducts c with
  | some _ =>
    exact ⟨fun Δ σ ρ hAdm m => ⟨hrel hls hls' hlen heq hAdm,
      hrel hls' hls hlen' (forall₂_equiv_symm heq) hAdm⟩,
      soundTy_indConst' hi hc fun hT => hS.ind_type hcE hT, trivial, trivial⟩
  | none =>
  refine ⟨fun Δ σ ρ hAdm m => ⟨hrel hls hls' hlen heq hAdm,
    hrel hls' hls hlen' (forall₂_equiv_symm heq) hAdm⟩, ?_, trivial, trivial⟩
  match hδ : LModel.δ c with
  | none => exact soundTy_ctorConst' hδ hi hc fun hcs => hS.ctor_type hcE hcs
  | some _ => exact soundTy_delta hδ hi hc hls hlen

/-- A constructor's declared type has only approximants of its telescope. -/
theorem SoundOn.ctorIncl {E : VEnv} (hS : SoundOn E) {Γ : List VExpr} {cn : Name} {ci : VConstant}
    {ls : List VLevel} {u : VLevel} (hcE : E.constants cn = some ci)
    (hT : [] ⊢ ci.type.instL ls : .sort u) {d t T c} (hc : CtorSpec cn d t T c)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) :
    TyIncl Γ (ci.type.instL ls) (ctorPi d T c ls) := by
  obtain rfl : ci = ⟨d.uvars, c.type⟩ := Option.some.inj ((hS.le.constants hcE).symm.trans hc.1.const)
  rcases hS.ctor_type hcE hc hls hlen with h | ⟨h, -⟩
  · rw [h]; exact .refl
  · obtain ⟨_, hpi⟩ := ctorPi_typed hc hls hlen
    exact (h.of_nil hT hpi).tyIncl

/-- `projIota`'s two sides have the same approximants: at a proof field both have only `⊥`;
otherwise the model reads the projection (`projIota_soundEq`). -/
theorem SoundOn.projIota_eq {E : VEnv} (hS : SoundOn E) {Γ : List VExpr}
    {s d t T c k f fs a ls As I X}
    (h1 : E.inducts s = some (d, t)) (h2 : d.types[t]? = some T) (h3 : T.ctors = [c])
    (h4 : c.fields[k]? = some f) (h5 : fs[k]? = some a) (h6 : ∀ l ∈ ls, l.WF LModel.U)
    (h7 : ls.length = d.uvars) (h8 : As.length = d.params.length)
    (h9 : fs.length = c.fields.length) (_h10 : I.length = T.indices.length)
    (h12 : (f.level.inst ls).WF LModel.U) (h13 : d.ProjAllowed c ls k)
    (_h15 : Γ ⊢ .appN (.const c.name ls) (As ++ fs) : .appN (.const s ls) (As ++ I))
    (h16 : Γ ⊢ c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) :
      .sort (f.level.inst ls))
    (_h17 : Γ ⊢ a : c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)))
    (ihP : SoundTy Γ (c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)))
      (.sort (f.level.inst ls)))
    (hty : SoundTy Γ (.proj s k (.appN (.const c.name ls) (As ++ fs)))
      (c.projType ls s k As (.appN (.const c.name ls) (As ++ fs))))
    (iha : SoundTy Γ a (c.projType ls s k As (.appN (.const c.name ls) (As ++ fs))))
    (hsf : CtorSF Γ (.appN (.const c.name ls) (As ++ fs)) X) :
    SoundEq Γ (.proj s k (.appN (.const c.name ls) (As ++ fs))) a := by
  cases h0 : (f.level.inst ls).isZero
  · have hnz : ¬f.level.inst ls ≈ .zero := fun e => by rw [VLevel.isZero_iff.2 e] at h0; cases h0
    obtain ⟨hc, hδ, hi, hpin⟩ := hS.ctor h1 h2 (by rw [h3]; exact List.mem_singleton_self _)
    exact projIota_soundEq h4 h5 h6 h7 h8 h9 h13 hnz hc hδ hi
      (ctorPi_entries_pinned (hpin h6 h7)) hsf
  · exact sound_of_proofs h12 (VLevel.isZero_iff.1 h0) h16 ihP hty iha

/-- **Soundness of `E`'s derivations, with the constructor spines they derive** (`CtorSF`): the
spine is what `projIota` and `projEta` rebuild the constructor's shape from. -/
theorem _root_.Lean4Lean.VEnv.IsDefEqStrong.soundOn' {E : VEnv} (hS : SoundOn E) {Γ : List VExpr}
    {t t' A : VExpr} (hΓ : ⊢ Γ) (H : E.IsDefEqStrong LModel.U Γ t t' A) :
    Sound Γ t t' A ∧ CtorSF Γ t A ∧ CtorSF Γ t' A := by
  induction H with
  | @symm _ _ _ _ hs ih =>
    have ⟨⟨he, hd, hpL, hpR⟩, s1, s2⟩ := ih hΓ
    exact ⟨⟨he.symm, hd.of_eq (hs.md hS) he, hpR, hpL⟩, s2, s1⟩
  | trans _ _ ih₁ ih₂ =>
    have ⟨⟨he₁, hd₁, hp₁, _⟩, s1, _⟩ := ih₁ hΓ
    have ⟨⟨he₂, _, _, hp₂⟩, _, s2⟩ := ih₂ hΓ
    exact ⟨⟨he₁.trans he₂, hd₁, hp₁, hp₂⟩, s1, s2⟩
  | @defeqDF _ _ _ _ _ _ _ hAB _ ihAB ih =>
    have ⟨⟨heAB, _, _, _⟩, _, _⟩ := ihAB hΓ
    have ⟨⟨he, hd, hpL, hpR⟩, s1, s2⟩ := ih hΓ
    exact ⟨⟨he, hd.of_tyEq (hAB.md hS) heAB, hpL, hpR⟩, s1.conv heAB, s2.conv heAB⟩
  | bvar hl =>
    exact ⟨⟨.refl, .bvar hl, trivial, trivial⟩, CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  | sortDF h1 _ h3 =>
    have h := Univ.sound h3
    exact ⟨⟨fun _ _ _ _ _ => ⟨fun hm => .sort (h ▸ hm.le_sort), fun hm => .sort (h ▸ hm.le_sort)⟩,
      soundTy_sort h1, trivial, trivial⟩, CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  | constDF h1 h2 h3 h4 h5 _ h7 _ ih7 _ =>
    refine ⟨sound_const_on hS hΓ h1 h2 h3 h4 h5 (h7.md hS).hasType.1,
      CtorSF.const fun hc hls hlen => hS.ctorIncl h1 (h7.md hS).hasType.1 hc hls hlen,
      CtorSF.const fun hc hls hlen => ?_⟩
    exact ((ih7 trivial).1.eq.of_nil (h7.md hS).hasType.1 (h7.md hS).hasType.2).tyIncl.trans
      (hS.ctorIncl h1 (h7.md hS).hasType.2 hc hls hlen)
  | @appDF _ A u B v f f' a a' _ _ hA hB hff' haa' hBB ihA ihB ihf iha ihBinst =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, (hA.md hS)⟩
    have ⟨⟨hef, hd_ihf, hpf, hpf'⟩, sf, sf'⟩ := ihf hΓ
    have ⟨⟨hea, hd_iha, hpa, hpa'⟩, _, _⟩ := iha hΓ
    have ⟨hBi, _, _⟩ := ihBinst hΓ
    have hAT := (ihA hΓ).1.ty.isTypeAt (hA.md hS)
    have hPB := (ihB hΓA).1.pin
    have hsa' := hd_iha.of_eq (haa'.md hS) hea
    refine ⟨⟨sound_app_eq (hff'.md hS) (haa'.md hS) hd_ihf hef hea, ?_,
      ⟨.of_sound hd_ihf (haa'.md hS).hasType.1, hpf, hpa⟩,
      ⟨.of_sound (hd_ihf.of_eq (hff'.md hS) hef) (haa'.md hS).hasType.2, hpf', hpa'⟩⟩,
      sf.app hΓ (hA.md hS) (hB.md hS) hPB (haa'.md hS).hasType.1 hAT.1 hAT.2.1 hd_iha
        hBi.ty.codeAt,
      CtorSF.conv (sf'.app hΓ (hA.md hS) (hB.md hS) hPB (haa'.md hS).hasType.2 hAT.1 hAT.2.1 hsa'
        (hBi.ty.of_eq (hBB.md hS) hBi.eq).codeAt) hBi.eq.symm⟩
    exact sound_app_dom (ihB hΓA).1.pin hΓ (hA.md hS) (hB.md hS) (haa'.md hS).hasType.1 hd_iha
      (hff'.md hS).hasType.1 hd_ihf (ihBinst hΓ).1.ty
  | @lamDF _ A A' u B v body body' _ _ hAA' hB _ hbody hbody' ihA ihB _ ihbody ihbody' =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, (hAA'.md hS).hasType.1⟩
    have hΓA' : ⊢ (A' :: _) := ⟨hΓ, _, (hAA'.md hS).hasType.2⟩
    have ⟨⟨heA, hd_ihA, hpA, hpA'⟩, _, _⟩ := ihA hΓ
    refine ⟨⟨sound_lam_eq (hAA'.md hS) heA hd_ihA (ihbody hΓA).1.eq (ihbody' hΓA').1.eq, ?_,
      ⟨hd_ihA.isTypeAt (hAA'.md hS).hasType.1, hpA, (ihbody hΓA).1.pin⟩,
      ⟨(hd_ihA.of_eq (hAA'.md hS) heA).isTypeAt (hAA'.md hS).hasType.2, hpA',
        (ihbody' hΓA').1.pin'⟩⟩, CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
    exact sound_lam_dom hΓ (hAA'.md hS).hasType.1 (hB.md hS) (hbody.md hS).hasType.1 hd_ihA
      (ihB hΓA).1.ty (ihbody hΓA).1.ty
  | forallEDF hu hv hAA' hB hB' ihA ihB ihB' =>
    have ⟨⟨heA, hd_ihA, hpA, hpA'⟩, _, _⟩ := ihA hΓ
    have ⟨⟨heB, hd_ihB, hpB, _⟩, _, _⟩ := ihB ⟨hΓ, _, (hAA'.md hS).hasType.1⟩
    have ⟨⟨heB', _, _, hpB'⟩, _, _⟩ := ihB' ⟨hΓ, _, (hAA'.md hS).hasType.2⟩
    refine ⟨⟨sound_forallE_eq (hAA'.md hS) (hB.md hS) (hB'.md hS) heA hd_ihA heB heB', ?_,
      ⟨hd_ihA.isTypeAt (hAA'.md hS).hasType.1, hpA, hpB⟩,
      ⟨(hd_ihA.of_eq (hAA'.md hS) heA).isTypeAt (hAA'.md hS).hasType.2, hpA', hpB'⟩⟩,
      CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
    exact .of_sort (sound_forallE_typedAt hd_ihA hd_ihB (hAA'.md hS).hasType.1)
      (.forallE (hAA'.md hS).hasType.1 (hB.md hS).hasType.1) ⟨hu, hv⟩
  | @beta _ A u B v e e' _ _ hA hB hbe he' _ _ ihA ihB ihe ihe' _ ihrhs =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, (hA.md hS)⟩
    have heq := sound_beta (ihe hΓA).1.pin hΓ (hA.md hS) (hbe.md hS) (he'.md hS) (ihA hΓ).1.ty
      (ihe' hΓ).1.ty
    have hraw : _ ⊢ .app (.lam A e) e' ≡ e.inst e' : B.inst e' :=
      VEnv.IsDefEq.beta (hbe.md hS) (he'.md hS)
    have hlam := sound_lam_dom hΓ (hA.md hS) (hB.md hS) (hbe.md hS) (ihA hΓ).1.ty (ihB hΓA).1.ty
      (ihe hΓA).1.ty
    refine ⟨⟨heq, (ihrhs hΓ).1.ty.of_eq hraw.symm heq.symm, ?_, (ihrhs hΓ).1.pin⟩,
      CtorSF.app_of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), (ihrhs hΓ).2.1⟩
    exact ⟨.of_sound hlam (he'.md hS), ⟨(ihA hΓ).1.ty.isTypeAt (hA.md hS), (ihA hΓ).1.pin,
      (ihe hΓA).1.pin⟩, (ihe' hΓ).1.pin⟩
  | @eta _ A u B v e _ _ hA _ _ he he' _ ihA _ _ ihe ihe' _ =>
    have heq : SoundEq _ (.lam A (.app e.lift (.bvar 0))) e := fun Δ σ ρ hAdm m =>
      ⟨fun h => sound_eta_to hΓ (hA.md hS) (he.md hS) (ihe hΓ).1.ty hAdm h,
        fun h => sound_eta_of hΓ (hA.md hS) (ihe hΓ).1.ty hAdm h⟩
    have hraw : _ ⊢ .lam A (.app e.lift (.bvar 0)) ≡ e : .forallE A B := .eta (he.md hS)
    refine ⟨⟨heq, (ihe hΓ).1.ty.of_eq hraw.symm heq.symm, ?_, (ihe hΓ).1.pin⟩,
      CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), (ihe hΓ).2.1⟩
    exact ⟨(ihA hΓ).1.ty.isTypeAt (hA.md hS), (ihA hΓ).1.pin,
      ⟨.of_sound (ihe' ⟨hΓ, _, (hA.md hS)⟩).1.ty (.bvar .zero), (ihe' ⟨hΓ, _, (hA.md hS)⟩).1.pin,
        trivial⟩⟩
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨and_pinned (sound_of_bot_at (ih₂ hΓ).1.ty.typedAt ?_ ?_) (ih₂ hΓ).1.pin
      (ih₃ hΓ).1.pin (.of_bot ?_), (ih₂ hΓ).2.1, (ih₃ hΓ).2.1⟩
    · intro _ _ _ hAdm _ h
      exact h.eq_bot_of_prop (ih₁ hΓ).1.ty (ih₂ hΓ).1.ty hAdm
    · intro _ _ _ hAdm _ h
      exact h.eq_bot_of_prop (ih₁ hΓ).1.ty (ih₃ hΓ).1.ty hAdm
    intro _ _ _ hAdm _ h
    exact h.eq_bot_of_prop (ih₁ hΓ).1.ty (ih₂ hΓ).1.ty hAdm
  | extra h1 h2 h3 h4 h5 h6 h7 _ _ ihT ihl0 ihr0 ihl ihr =>
    exact ⟨⟨(hS.extra h1 h2 h3 h4 (h5.md hS) (ihT trivial).1 (ihl0 trivial).1
      (ihr0 trivial).1).of_nil (h6.md hS) (h7.md hS), (ihl hΓ).1.ty, (ihl hΓ).1.pin,
      (ihr hΓ).1.pin⟩, (ihl hΓ).2.1, (ihr hΓ).2.1⟩
  | projDF h1 h2 h3 h4 h5 h6 h7 h8 _ _ _ _ _ _ he hPT _ ihe ihPT =>
    exact ⟨sound_projDF hΓ (hS.le.inducts h1) ((List.getOpt_eq_getElem? _ _).symm.trans h2) h3
      ((List.getOpt_eq_getElem? _ _).symm.trans h4) h5 h6 h7 h8 (he.md hS) (hPT.md hS)
      (ihe hΓ).1 (ihPT hΓ).1, CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  | projIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h12 h13 _ h15 h16 h17 _ ihX ihP iha =>
    have h2' := (List.getOpt_eq_getElem? _ _).symm.trans h2
    have h4' := (List.getOpt_eq_getElem? _ _).symm.trans h4
    have h5' := (List.getOpt_eq_getElem? _ _).symm.trans h5
    have hty := soundTy_proj hΓ (hS.le.inducts h1) h2' h3 h4' h6 h7 h8 h10 (h15.md hS) (h16.md hS)
      (ihX hΓ).1.ty (ihP hΓ).1.ty (ihP hΓ).1.pin
    refine ⟨⟨?_, hty, (ihX hΓ).1.pin, (iha hΓ).1.pin⟩, CtorSF.of_head (fun _ _ h => by cases h) (fun _ _ h => by cases h), (iha hΓ).2.1⟩
    exact hS.projIota_eq h1 h2' h3 h4' h5' h6 h7 h8 h9 h10 h12 h13 (h15.md hS) (h16.md hS)
      (h17.md hS) (ihP hΓ).1.ty hty (iha hΓ).1.ty (ihX hΓ).2.1
  | projEta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hT he hr ihT ihe ihr =>
    have h2' := (List.getOpt_eq_getElem? _ _).symm.trans h2
    obtain ⟨hc, hδ, hi, hpin⟩ := hS.ctor h1 h2' (by rw [h3]; exact List.mem_singleton_self _)
    exact ⟨⟨projEta_soundEq hΓ (hS.le.inducts h1) h2' h3 h4 h5 h6 h7 h8 h9 (he.md hS)
      (ihe hΓ).1.ty hc hδ hi (ctorPi_entries_pinned (hpin h6 h7)) (ihr hΓ).2.1,
      (ihe hΓ).1.ty, (ihe hΓ).1.pin, (ihr hΓ).1.pin⟩, (ihe hΓ).2.1, (ihr hΓ).2.1⟩

theorem _root_.Lean4Lean.VEnv.IsDefEqStrong.soundOn {E : VEnv} (hS : SoundOn E) {Γ : List VExpr}
    {t t' A : VExpr} (hΓ : ⊢ Γ) (H : E.IsDefEqStrong LModel.U Γ t t' A) : Sound Γ t t' A :=
  (H.soundOn' hS hΓ).1

theorem _root_.Lean4Lean.VEnv.IsDefEq.soundOn {E : VEnv} (hS : SoundOn E) (hE : E.Ordered)
    {Γ : List VExpr} {t t' A : VExpr} (hΓE : OnCtx Γ (E.IsType LModel.U)) (hΓ : ⊢ Γ)
    (H : E.IsDefEq LModel.U Γ t t' A) : Sound Γ t t' A :=
  (H.strong hE hΓE).soundOn hS hΓ

end Lean4Lean.Labelled
