import Lean4Lean.Theory.Typing.Labelled.Directed

/-! # Soundness

`Interp` is the core definition; everything else about it is a lemma.
This file adds the one piece of genuinely *new data* rather than a
property of `Interp` — the saturating form of semantic typing — states
what soundness says, and proves it rule by rule.

intgrah bundles its properties into `RawTermProperties` and
`RawJudgment`, because they are established simultaneously by one
induction over a structure that also carries category-theoretic data.  We
do not need the bundle: naturality and the substitution lemma are
unconditional facts about `Interp`, so they are lemmas in `Interp.lean`,
directedness is an induction of its own in `Directed.lean`, and only the
two judgment-indexed properties — `SoundEq` and `SoundTy` — are stated
here.

| his | here |
|---|---|
| `SourceAdmissible σ ρ` | `Adm` |
| `HasIdeality Γ t` | `SoundDir`, an induction of its own first |
| `HasRenaming` + `HasSubstitution` | a lemma: `Interp.subst` |
| reindexing along `σ` (functoriality, free) | a lemma: `Interp.subst` |
| `HasEquality Γ t t'` | `SoundEq` |
| `HasFixedness Γ t A` | `SoundTy` |
| `PiReady Γ A B` | absent; it collapses into directedness |
| `RawJudgment` (6 fields) | `SoundEq` and `SoundTy`, proved together |

Two of his notions have no counterpart because they are artefacts of the
ideal-theoretic setting rather than content: `RawValue = ΩLower` (a value
is a single shape here, and the lower set is `Interp`'s own downward
closure) and the `rank`/`piStage`/`piLimit` fixed point (the level index
does that work). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## Substitution and the merges, which need directedness

These are lemmas about `Interp` alone, but every one of them needs two
approximants of a substituted slot to have a common upper bound, so they
sit after `VEnv.IsDefEq.dir` rather than beside the rest of `Interp`'s theory.
None of them carries a directedness premise: directedness comes from the
stage's typing (`SubstEq.dir`), which they carry anyway, for the
strengthening and for knowing where the substitution ends. -/

/-- The merge under a binder, shared by every clause that has one: each
element of the list contributes a valuation whose slot `0` is the
binder's own and whose tail approximates `θ`, and the tails fold to one
valuation that serves them all. -/
theorem Interp.body_merge {Δ Γ₀ Γ' Γ'' : List VExpr} {A₀ : VExpr} {α : Type} {b : VExpr}
    {θ σ ρ} (hΔ : ⊢ Δ)
    (hΓ' : ⊢ Γ') (Wθ : SubstEq Γ' θ θ Γ₀) (WΓ : Ctx.Lift' (.skip .refl) Γ' Γ'')
    (W : SubstEq Δ σ σ Γ') (hwρ : Valuation.WF Δ Γ' ρ)
    {l : List α} {tm : α → VExpr} {inp out : α → TShape}
    (hdcons : ∀ e ∈ l, SubstEq Δ (σ.cons (tm e)) (σ.cons (tm e)) Γ'')
    (ih : ∀ {e : α}, e ∈ l → ∀ {m₂},
      Interp Δ Γ'' (b.subst θ.lift) (σ.cons (tm e)) (ρ.push (inp e)) m₂ →
      ∃ ρ', Interp Δ (A₀ :: Γ₀) b (θ.lift.comp (σ.cons (tm e))) ρ' m₂ ∧
        Valuation.Approx Δ Γ'' (A₀ :: Γ₀) θ.lift (σ.cons (tm e)) (ρ.push (inp e)) ρ')
    (hbody : ∀ e ∈ l, Interp Δ Γ'' (b.subst θ.lift) (σ.cons (tm e)) (ρ.push (inp e)) (out e)) :
    ∃ ρ', Valuation.Approx Δ Γ' Γ₀ θ σ ρ ρ' ∧
      ∀ e ∈ l, Interp Δ (A₀ :: Γ₀) b ((θ.comp σ).cons (tm e)) (ρ'.push (inp e)) (out e) := by
  -- one valuation per element, by the induction hypothesis
  obtain ⟨ps, hps, hall⟩ := List.exists_pairs (β := Valuation)
    (P := fun e ρ'' => Interp Δ (A₀ :: Γ₀) b ((θ.lift).comp (σ.cons (tm e))) ρ'' (out e) ∧
      Valuation.Approx Δ Γ'' (A₀ :: Γ₀) θ.lift (σ.cons (tm e)) (ρ.push (inp e)) ρ'')
    (fun e he => ih he (hbody e he))
  -- their tails approximate `θ` at the outer stage, and fold to one
  have htail (ρ'') (hρ'' : ρ'' ∈ ps.map (fun p => p.2.tail)) :
      Valuation.Approx Δ Γ' Γ₀ θ σ ρ ρ'' := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hρ''
    refine fun {_ _} hlk => unweak_slot hΔ hΓ' WΓ (Wθ.lookup hlk) ?_ ((hall p hp).2 (.succ hlk))
    exact hdcons p.1 (hps ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
  obtain ⟨hAj, hles⟩ := Valuation.Approx.foldr hΔ W hwρ hΓ' Wθ htail
  refine ⟨_, hAj, fun e he => ?_⟩
  -- the element's own valuation is below the fold, slot by slot
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ps, p.1 = e := by
    have : e ∈ ps.map Prod.fst := hps ▸ he
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 this
    exact ⟨p, hp, hpe⟩
  have hzero : TShape.LE Δ (p.2 0) (inp p.1) :=
    le_bvar (Γ := Γ'') (i := 0) (σ := σ.cons (tm p.1)) ((hall p hp).2 .zero)
  refine mono_val hΔ (fun {_ _} hlk => ?_)
    (Subst.lift_comp_cons (θ := θ) (σ := σ) (e := tm p.1) ▸ (hall p hp).1)
  cases hlk with
  | zero => exact hzero
  | succ hlk => exact hles _ (List.mem_map.2 ⟨p, hp, rfl⟩) hlk

/-- **Saturation carries under a binder.**  The binder's own slot `y` is
kept, and the tail is saturated by the hypothesis — so the valuation
never grows except where the substitution's own argument lives, which is
why this closes instead of cascading.

`hd` is what the binder costs: *somewhere* among the valuations
approximating `θ`, the annotation has an approximant typing `y`.  At a
graph entry that is the clause's own `hdom` transported. -/
theorem _root_.Lean4Lean.VExpr.Subst.Saturates.lift {Δ Γ Γ' : List VExpr} {A : VExpr} {u : VLevel} {θ σ ρ : _} {e y}
    (hΔ : ⊢ Δ) (hΓ : ⊢ Γ) (hΓ' : ⊢ Γ')
    (Wθ : SubstEq Γ' θ θ Γ) (Wσ : SubstEq Δ σ σ Γ')
    (hwρ : ρ.WF Δ Γ')
    (hcons : SubstEq Δ (σ.cons e) (σ.cons e) (A.subst θ :: Γ'))
    (hwy : y.WF Δ) (hAt : Γ ⊢ A : .sort u) (hAty : IsTypeAt Γ A)
    (hd : ∃ ρ_d d, ρ.Approx Δ Γ' Γ θ σ ρ_d ∧
      Interp Δ Γ A (θ.comp σ) ρ_d d ∧ d.Named Δ y e)
    (hSat : θ.Saturates Δ Γ Γ' σ ρ) :
    θ.lift.Saturates Δ (A :: Γ) (A.subst θ :: Γ') (σ.cons e) (ρ.push y) := by
  intro ρ' hρ'
  obtain ⟨ρ_d, d, hApd, hdI, hyd⟩ := hd
  -- the tail approximates `θ` one context down
  have htail : ρ.Approx Δ Γ' Γ θ σ ρ'.tail := by
    intro i A' hlk
    exact Interp.unweak_slot hΔ hΓ' (.skip .refl) (Wθ.lookup hlk) hcons (hρ' (.succ hlk))
  -- saturate the tail together with the annotation's witness
  obtain ⟨hApj, hlj₁, hlj₂⟩ := htail.join hΔ Wσ hwρ hΓ' Wθ hApd
  obtain ⟨ρ'', hle, hAp, hAdm⟩ := hSat hApj
  refine ⟨ρ''.push y, fun {_ _} hlk => ?_, fun {_ _} hlk => ?_, ?_⟩
  · cases hlk with
    | zero => exact Interp.le_bvar (i := 0) (ρ := ρ.push y) (hρ' .zero)
    | succ hlk => exact (hlj₁ hlk).trans hΔ (hle hlk)
  · cases hlk with
    | zero => exact .bvar .zero (.refl hwy)
    | succ hlk
    have hAi : Interp Δ Γ' (θ _) ((σ.cons e).lift_l Lift.refl.skip) ρ (ρ'' _) := hAp hlk
    show Interp Δ _ (θ _).lift _ _ _
    rw [lift_eq_lift']
    exact Interp.weak' (Γ' := A.subst θ :: Γ') (ρ' := ρ.push y) hΓ' hAi (.skip .refl) fun _ => rfl
  · -- and the extended valuation is admissible, by `Adm.cons`
    have hdI' : Interp Δ Γ A (θ.comp σ) ρ'' d :=
      hdI.mono_val hΔ (fun {_ _} hlk => (hlj₂ hlk).trans hΔ (hle hlk))
    have hstage : (θ.lift).comp (σ.cons e) = (θ.comp σ).cons e := by
      funext i; cases i with | zero => rfl | succ i => exact lift_subst_cons
    rw [hstage]
    have Wcomp : SubstEq Δ ((θ.comp σ).cons e) ((θ.comp σ).cons e) (A :: Γ) := by
      refine .cons (Wσ.comp hΔ Wθ) hAt ?_
      cases hcons with | cons _ _ hhd
      show Δ ⊢ e ≡ e : A.subst (θ.comp σ)
      rw [← subst_subst]
      exact hhd
    exact hAdm.cons Wcomp hΓ hdI' ⟨hyd, hAty.2.1 hAdm hdI'⟩

/-- **Substitution in the term, the analytic direction.**  An approximant
of `t[θ]` is an approximant of `t` at the composed stage, under *some*
valuation whose slots approximate the `θ i`.

The clauses' `Γ`-level premises come back from the subject's typing by
shallow inversion (`Basic.lean`), and their
semantic ones — a binder's annotation being a type, an application's label
being the function's own — from `VExpr.Pinned`, which is the original's
`HasFixedness` threaded structurally.  The `bvar` case is where the
valuation is built (slot `i` holds the approximant, every other slot
`⊥`), and the merges are `Valuation.Approx.foldr`, through `body_merge`
under a binder.

Directedness of each in-range `θ i` is read off `SubstEq.dir`, which
is why this sits after `VEnv.IsDefEq.dir` and carries no premise of its own
for it; `popl27` uses its global `compat_join` here.  Labels need no stage
lemma, `A[θ ∘ σ]` and `A[θ][σ]` being equal on the nose
(`subst_subst`). -/
theorem Interp.to_substTerm {Δ : List VExpr} (hΔ : ⊢ Δ)
    {t : VExpr} {Γ Γ' : List VExpr} {θ σ ρ m T} (hΓ : ⊢ Γ) (hAnn : Γ ⊢ t : T)
    (hPin : t.Pinned Γ) (hΓ' : ⊢ Γ') (Wθ : SubstEq Γ' θ θ Γ) (Wσ : SubstEq Δ σ σ Γ')
    (hAdm : Adm Δ Γ' σ ρ) (hSat : θ.Saturates Δ Γ Γ' σ ρ)
    (H : Interp Δ Γ' (t.subst θ) σ ρ m) :
    ∃ ρ', Interp Δ Γ t (θ.comp σ) ρ' m ∧ ρ.Approx Δ Γ' Γ θ σ ρ' := by
  induction t generalizing Γ Γ' θ σ ρ m T with
  | bvar i =>
    obtain ⟨A, hlk⟩ := hAnn.bvar_regular hΓ (.inl rfl)
    refine ⟨fun j => if j = i then m else .bot, .bvar hlk ?_, fun {j _} _ => ?_⟩
    · simp only [ite_eq_left]; exact .refl H.wf
    · by_cases hj : j = i
      · subst hj; simpa using H
      · simp only [ite_eq_right hj]; exact .bot
  | sort u =>
    cases H with
    | bot => exact ⟨.nil, .bot, .nil⟩
    | sort hle => exact ⟨.nil, .sort hle, .nil⟩
  | const c ls =>
    cases H with
    | bot => exact ⟨.nil, .bot, .nil⟩
    | const h1 h2 h3 h4 h5 h6 h7 h8 => exact ⟨.nil, .const h1 h2 h3 h4 h5 h6 h7 h8, .nil⟩
    | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact ⟨.nil, .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, .nil⟩
    | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact ⟨.nil, .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12, .nil⟩
    | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      exact ⟨.nil, .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14, .nil⟩
    | quotConst h1 h2 h3 h4 h5 h6 => exact ⟨.nil, .quotConst h1 h2 h3 h4 h5 h6, .nil⟩
    | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact ⟨.nil, .mkConst h1 h2 h3 h4 h5 h6 h7 h8, .nil⟩
    | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      exact ⟨.nil, .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13, .nil⟩
  | proj s k e ih =>
    obtain ⟨_, hAe⟩ := hAnn.proj_regular hΓ (.inl rfl)
    cases H with
    | bot => exact ⟨.nil, .bot, .nil⟩
    | proj hx hy hc hle =>
    obtain ⟨ρ', hx', hA⟩ := ih hΓ hAe hPin hΓ' Wθ Wσ hAdm hSat hx
    exact ⟨ρ', .proj hx' hy hc hle, hA⟩
  | app F a ihF iha =>
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := hAnn.app_regular hΓ (.inl rfl)
    obtain ⟨hpin, hPF, hPa⟩ := hPin
    cases H with | bot => exact ⟨.nil, .bot, .nil⟩ | app hF hx hev hle hty
    obtain ⟨ρ₁, hF', hA₁⟩ := ihF hΓ hAF hPF hΓ' Wθ Wσ hAdm hSat hF
    obtain ⟨ρ₂, hx', hA₂⟩ := iha hΓ hAa hPa hΓ' Wθ Wσ hAdm hSat hx
    obtain ⟨hAj, hl₁, hl₂⟩ := hA₁.join hΔ Wσ hAdm.wf hΓ' Wθ hA₂
    obtain ⟨ρ₃, hle₃, hAp₃, hAdm₃⟩ := hSat hAj
    rw [subst_subst] at hev
    have hF₃ := hF'.mono_val hΔ (fun {_ _} hlk => (hl₁ hlk).trans hΔ (hle₃ hlk))
    refine ⟨ρ₃, .app hF₃ ?_ hev hle (hpin hAdm₃ hF₃), hAp₃⟩
    exact hx'.mono_val hΔ (fun {_ _} hlk => (hl₂ hlk).trans hΔ (hle₃ hlk))
  | lam A b ihA ihb =>
    obtain ⟨⟨u, hA⟩, _, hAb⟩ := hAnn.lam_regular hΓ (.inl rfl)
    have hAA := hA
    obtain ⟨hAty, hPA, hPb⟩ := hPin
    have hAθ : Γ' ⊢ A.subst θ ≡ A.subst θ : .sort u := hA.Lsubst hΓ' Wθ
    cases H with
    | bot => exact ⟨.nil, .bot, .nil⟩
    | @lam _ _ _ _ n g d _ _ hAint hdty hwf hNV hbody hle
    simp only [subst_subst] at hwf hle
    -- the entries' label terms are typed at the annotation, so each
    -- extends the stage
    have hcons (e) (he : e ∈ g) :
        SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A.subst θ :: Γ') := by
      refine .cons Wσ hAθ ?_
      show Δ ⊢ e.tm ≡ e.tm : (A.subst θ).subst σ
      rw [subst_subst]
      exact (hwf.2.2.1.1 e he).2.1
    -- the source-side `isType`, through the `Γ`-side one
    have hisTypeSrc' (b) (hb : Interp Δ Γ' (A.subst θ) σ ρ b) :
        b.HasType Δ .type ∧ b.WF Δ ((A.subst θ).subst σ) := by
      obtain ⟨ρ_b, hb', hApb⟩ := ihA hΓ hAA hPA hΓ' Wθ Wσ hAdm hSat hb
      obtain ⟨ρ_s, hles, hAps, hAdms⟩ := hSat hApb
      rw [subst_subst]
      have hb := hb'.mono_val hΔ hles
      exact ⟨hAty.1.apply hAdms hb, hAty.2.1 hAdms hb⟩
    have hisTypeSrc := fun b hb => (hisTypeSrc' b hb).1
    have hAdmE : ∀ e ∈ g, Adm Δ (A.subst θ :: Γ') (σ.cons e.tm) (ρ.push e.inp.T) :=
      fun e he => Adm.cons hAdm (hcons e he) hΓ' hAint ⟨hNV e he, (hisTypeSrc' _ hAint).2⟩
    have hSatE (e) (he : e ∈ g) : Subst.Saturates Δ (A :: Γ) (A.subst θ :: Γ')
        θ.lift (σ.cons e.tm) (ρ.push e.inp.T) := by
      obtain ⟨ρ_d, hd', hApd⟩ := ihA hΓ hAA hPA hΓ' Wθ Wσ hAdm hSat hAint
      refine .lift hΔ hΓ hΓ' Wθ Wσ hAdm.wf (hcons e he) ?_ hA hAty ?_ hSat
      · exact TShape.WF.T.2 (hwf.2.2.1.1 e he).2.2.1
      exact ⟨ρ_d, _, hApd, hd', hNV e he⟩
    obtain ⟨ρ₁, hA', hAp₁⟩ := ihA hΓ hAA hPA hΓ' Wθ Wσ hAdm hSat hAint
    obtain ⟨ρ₂, hAp₂, hbody'⟩ :=
      body_merge (Γ₀ := Γ) (A₀ := A) (b := b) hΔ hΓ' Wθ (.skip .refl) Wσ hAdm.wf
        (l := g) (tm := fun e => e.tm) (inp := fun e => e.inp.T)
        (out := fun e => e.out.T) hcons
        (fun {e} he {m₂} hb₂ =>
          ihb ⟨hΓ, _, hA⟩ hAb hPb ⟨hΓ', _, hAθ⟩ (Wθ.lift hA) (hcons e he)
            (hAdmE e he) (hSatE e he) hb₂)
        hbody
    obtain ⟨hAj, hl₁, hl₂⟩ := Valuation.Approx.join hΔ Wσ hAdm.wf hΓ' Wθ hAp₁ hAp₂
    refine ⟨_, .lam (mono_val hΔ hl₁ hA') hdty hwf hNV (fun e he => ?_) hle ⟨u, hA⟩, hAj⟩
    refine mono_val hΔ (fun {_ _} hlk => ?_) (hbody' e he)
    cases hlk with
    | zero => exact TShape.LE.refl (hwf.2.2.1.1 e he).2.2.1
    | succ hlk => exact hl₂ hlk
  | forallE A B ihA ihB =>
    obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.forallE_regular (.inl rfl)
    have hAA := hA
    have hAB := hB
    obtain ⟨hAty, hPA, hPB⟩ := hPin
    have hAθ : Γ' ⊢ A.subst θ ≡ A.subst θ : .sort u := hA.Lsubst hΓ' Wθ
    cases H with
    | bot => exact ⟨.nil, .bot, .nil⟩
    | @forallE _ _ _ _ n g d _ _ hAint hdty hwf hNV hbody hle
    simp only [subst_subst, ← Subst.comp_lift] at hwf hle
    have hcons (e) (he : e ∈ g) :
        SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A.subst θ :: Γ') := by
      refine .cons Wσ hAθ ?_
      show Δ ⊢ e.tm ≡ e.tm : (A.subst θ).subst σ
      rw [subst_subst]
      exact (hwf.2.2.2.1.1 e he).2.1
    have hisTypeSrc' (b) (hb : Interp Δ Γ' (A.subst θ) σ ρ b) :
        b.HasType Δ .type ∧ b.WF Δ ((A.subst θ).subst σ) := by
      obtain ⟨ρ_b, hb', hApb⟩ := ihA hΓ hAA hPA hΓ' Wθ Wσ hAdm hSat hb
      obtain ⟨ρ_s, hles, hAps, hAdms⟩ := hSat hApb
      rw [subst_subst]
      have hb := hb'.mono_val hΔ hles
      exact ⟨hAty.1.apply hAdms hb, hAty.2.1 hAdms hb⟩
    have hisTypeSrc := fun b hb => (hisTypeSrc' b hb).1
    have hAdmE : ∀ e ∈ g, Adm Δ (A.subst θ :: Γ') (σ.cons e.tm) (ρ.push e.inp.T) :=
      fun e he => Adm.cons hAdm (hcons e he) hΓ' hAint ⟨hNV e he, (hisTypeSrc' _ hAint).2⟩
    have hSatE (e) (he : e ∈ g) : Subst.Saturates Δ (A :: Γ) (A.subst θ :: Γ')
        θ.lift (σ.cons e.tm) (ρ.push e.inp.T) := by
      obtain ⟨ρ_d, hd', hApd⟩ := ihA hΓ hAA hPA hΓ' Wθ Wσ hAdm hSat hAint
      refine .lift hΔ hΓ hΓ' Wθ Wσ hAdm.wf (hcons e he) ?_ hA hAty ?_ hSat
      · exact TShape.WF.T.2 (hwf.2.2.2.1.1 e he).2.2.1
      exact ⟨ρ_d, _, hApd, hd', hNV e he⟩
    obtain ⟨ρ₁, hA', hAp₁⟩ := ihA hΓ hAA hPA hΓ' Wθ Wσ hAdm hSat hAint
    obtain ⟨ρ₂, hAp₂, hbody'⟩ :=
      body_merge (Γ₀ := Γ) (A₀ := A) (b := B) hΔ hΓ' Wθ (.skip .refl) Wσ hAdm.wf
        (l := g) (tm := fun e => e.tm) (inp := fun e => e.inp.T)
        (out := fun e => e.out.T) hcons
        (fun {e} he {m₂} hb₂ =>
          ihB ⟨hΓ, _, hA⟩ hAB hPB ⟨hΓ', _, hAθ⟩ (Wθ.lift hA) (hcons e he)
            (hAdmE e he) (hSatE e he) hb₂)
        hbody
    obtain ⟨hAj, hl₁, hl₂⟩ := Valuation.Approx.join hΔ Wσ hAdm.wf hΓ' Wθ hAp₁ hAp₂
    refine ⟨_, .forallE (mono_val hΔ hl₁ hA') hdty hwf hNV ?_ hle ⟨u, hA⟩ ⟨v, hB⟩, hAj⟩
    intro e he
    refine mono_val hΔ (fun {_ _} hlk => ?_) (hbody' e he)
    cases hlk with
    | zero => exact TShape.LE.refl (hwf.2.2.2.1.1 e he).2.2.1
    | succ hlk => exact hl₂ hlk

-- Stage invariance under a definitionally equal stage is **not** a lemma
-- about `Interp`: for a raw `t` it is false.  Take `t = .forallE A B` with
-- `A` ill-typed in `Γ` but `A[σ]` typed in `Δ`; the `forallE` rule holds
-- with label `A[σ]`, and nothing relates `A[σ']` to it, because no rule
-- types a label in `Γ` -- `hlab` types it in `Δ`.  So the statement has to
-- be indexed by a typing derivation of `t`, and it is `VEnv.IsDefEq.stage`
-- (`Directed.lean`).

/-- The stage an instantiation is read at: `(one a).comp σ` is `σ`
extended by `a[σ]`. -/
theorem _root_.Lean4Lean.VExpr.Subst.one_comp {a : VExpr} {σ : Subst} :
    (VExpr.Subst.one a).comp σ = σ.cons (a.subst σ) := by
  rw [VExpr.Subst.cons_comp, VExpr.Subst.id_comp]

theorem Bool.le_true' (r : Bool) : r ≤ true := by cases r <;> decide

/-! ## What soundness says

Each is quantified over a **stage**: a context to live in, a typed
substitution into it, and an admissible valuation.  His stage is only the
substitution, because his contexts are well formed by construction and his
substitutions are morphisms; ours has to carry both facts explicitly,
which is the "no quotient, preservation lemmas instead" policy applied to
the presheaf structure. -/

/-- The two terms have the same approximants at every stage: `popl27`'s
`SoundEq`, his `HasEquality`, and the semantic content of a definitional
equality. -/
def SoundEq (Γ : List VExpr) (t t' : VExpr) : Prop :=
  ∀ {{Δ σ ρ}}, Adm Δ Γ σ ρ →
    ∀ {m}, Interp Δ Γ t σ ρ m ↔ Interp Δ Γ t' σ ρ m

/-- **Semantic typing, in its saturating form**: every approximant of `t`
is below an approximant that is *hereditarily* typed at an approximant of
`A`.

This is the original's `HasFixedness` — `rawExtend ⟦A⟧ ⟦t⟧ = ⟦t⟧` — read
through "ideal = set of approximants".  Hereditary typing is not itself
downward closed, and this form is: it is what every slot in the model
needs (`Adm`), and what η reads its typed inputs off. -/
def SoundTy (Γ : List VExpr) (t A : VExpr) : Prop :=
  ∀ {{Δ : List VExpr}} {{σ ρ}}, Adm Δ Γ σ ρ →
    ∀ {m}, Interp Δ Γ t σ ρ m →
      ∃ m' a, Interp Δ Γ t σ ρ m' ∧ TShape.LE Δ m m' ∧
        Interp Δ Γ A σ ρ a ∧ TShape.Slot Δ (A.subst σ) a (t.subst σ) m'

/-- **And so every approximant is typed at an approximant of `A`.**
Typing is lower-closed
(`TShape.HasType.mono_l`), so the saturating witness can be discarded. -/
theorem SoundTy.approx {Γ : List VExpr} {t A : VExpr} (h : SoundTy Γ t A)
    ⦃Δ σ ρ⦄ (hAdm : Adm Δ Γ σ ρ) {m} (hm : Interp Δ Γ t σ ρ m) :
    ∃ a, Interp Δ Γ A σ ρ a ∧ m.HasType Δ a := by
  have hΔ := hAdm.ctx
  obtain ⟨_, a, _, hle, ha, hdom, _⟩ := h hAdm hm
  exact ⟨a, ha, hdom.hasType.mono_l hΔ hle⟩

/-- At a filtering code saturation is just typing:
nothing below such a code binds, so `Named` is `HasType` there, and the
names are read as codes, where they are downward closed. -/
theorem SoundTy.of_typedAt {Γ : List VExpr} {t A : VExpr}
    (hnb : ∀ {Δ : List VExpr} {σ ρ : _} {a : TShape}, Interp Δ Γ A σ ρ a → ¬ a.IsBinder)
    (h : TypedAt Γ t A) (hct : CodeAt Γ t) (hcA : CodeAt Γ A) : SoundTy Γ t A := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨a, ha, hty⟩ := h hAdm hm
  exact ⟨m, a, hm, .refl hty.wf.1, ha, .base (hnb ha) hty (hct hAdm hm), hcA hAdm ha⟩

/-- An atom's approximants are below one canonical top shape. -/
theorem CodeAt.of_top {Γ : List VExpr} {t : VExpr} {s : TShape}
    (hle : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.LE Δ s)
    (hs : ∀ {Δ : List VExpr} {σ}, ⊢ Δ → SubstEq Δ σ σ Γ → s.WF Δ (t.subst σ)) :
    CodeAt Γ t := by
  intro Δ σ ρ hAdm m hm
  exact (hs hAdm.ctx hAdm.stage).mono hAdm.ctx (hle hm)

theorem CodeAt.sort {Γ : List VExpr} {r : VLevel} (hr : r.WF LModel.U) : CodeAt Γ (.sort r) :=
  of_top Interp.le_sort (s := .sort (Univ.mk r)) fun _ _ =>
    (TShape.WF.sort_iff (k := 0)).2 ⟨r, rfl, .refl (VEnv.HasType.sort hr)⟩

/-- At a sort the code only filters. -/
theorem SoundTy.of_sort {Γ : List VExpr} {t : VExpr} {r : VLevel} (h : TypedAt Γ t (.sort r))
    (hct : CodeAt Γ t) (hr : r.WF LModel.U) : SoundTy Γ t (.sort r) :=
  .of_typedAt (fun ha => TShape.not_binder_of_le ha.le_sort id) h hct (.sort hr)

theorem SoundTy.codeAt {Γ : List VExpr} {T : VExpr} {u : VLevel} (h : SoundTy Γ T (.sort u)) :
    CodeAt Γ T := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  obtain ⟨m', _, hm', hle, _, hNV, _⟩ := h hAdm hm
  exact hNV.wf.mono hΔ hle

/-- Saturation transports along an equality of terms, both sides being
the same set of approximants; the slot carries its own code, so moving
the name along the equation takes nothing extra (`Slot.defeq`). -/
theorem SoundTy.of_eq {Γ : List VExpr} {t t' A : VExpr} (hs : Γ ⊢ t ≡ t' : A)
    (he : SoundEq Γ t t') (h : SoundTy Γ t A) : SoundTy Γ t' A := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  obtain ⟨m', c, hm', hle, hc, hslot⟩ := h hAdm ((he hAdm).2 hm)
  exact ⟨m', c, (he hAdm).1 hm', hle, hc, hslot.defeq hΔ (hs.Lsubst hΔ W)⟩

/-- And along an equality of *types*, which is what `defeqDF` moves. -/
theorem SoundTy.of_tyEq {Γ : List VExpr} {t A B : VExpr} {u : VLevel} (hs : Γ ⊢ A ≡ B : .sort u)
    (hAB : SoundEq Γ A B) (h : SoundTy Γ t A) : SoundTy Γ t B := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  obtain ⟨m', c, hm', hle, hc, hslot⟩ := h hAdm hm
  exact ⟨m', c, hm', hle, (hAB hAdm).1 hc, hslot.conv (TyEq.symm (.step (hs.Lsubst hΔ W)))⟩

/-- **A variable's slot is hereditarily typed and names the variable** —
that is what `Adm` says, and it is the base case of saturation. -/
theorem SoundTy.bvar {Γ : List VExpr} {i : Nat} {A : VExpr} (hl : Lookup Γ i A) :
    SoundTy Γ (.bvar i) A := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨a, ha, hn, hac⟩ := hAdm.lookupCanon hl
  exact ⟨ρ i, a, .bvar hl (.refl (hAdm.wf hl)), hm.le_bvar, ha, hn, hac⟩

theorem SoundEq.refl {Γ : List VExpr} {t : VExpr} : SoundEq Γ t t :=
  fun _ _ _ _ _ => .rfl

theorem SoundEq.symm {Γ : List VExpr} {t t' : VExpr} (h : SoundEq Γ t t') : SoundEq Γ t' t :=
  fun _ _ _ hA => (h hA).symm

theorem SoundEq.trans {Γ : List VExpr} {t t' t'' : VExpr}
    (h : SoundEq Γ t t') (h' : SoundEq Γ t' t'') : SoundEq Γ t t'' :=
  fun _ _ _ hA => (h hA).trans (h' hA)

-- There is no `Adm.subst`.  Moving a judgment to a later stage is only
-- ever needed inside directedness, whose hypothesis is `Valuation.WF`, and
-- that moves by `TShape.WF.subst` slotwise (`Valuation.WF.subst`).
-- intgrah needs `SourceAdmissible.pullback` because its admissibility
-- carries the decoder fixed-point condition on every slot.

/-! ## Terms with no rule but `bot`

A projection is interpreted by `⊥` and nothing else, so soundness is
automatic for any congruence relating two such terms. -/

/-- Soundness for a congruence between two terms that only `⊥` approximates. -/
theorem sound_of_bot {Γ : List VExpr} {t t' A : VExpr}
    (h : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.2 = .bot)
    (h' : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t' σ ρ m → m.2 = .bot) :
    SoundEq Γ t t' ∧ TypedAt Γ t A :=
  ⟨fun _ _ _ _ _ => ⟨fun hm => .of_bot (h hm), fun hm => .of_bot (h' hm)⟩,
    fun _ _ _ _ _ hm => ⟨.bot, .of_bot rfl, .bot_bot (h hm)⟩⟩

/-! ## Proof irrelevance

Everything typed at a proposition collapses to `⊥`, which is what makes
the `proofIrrel` rule sound: the two proofs have the same approximants
because both have only `⊥`.

The proof is `TShape.HasType.proofIrrel`, applied directly: with typing
over `TShape` there is nothing to normalise, since both `mono_r` and the
order are level-free. -/

theorem Interp.eq_bot_of_prop {Γ : List VExpr} {p t : VExpr}
    (hp : SoundTy Γ p .prop) (ht : SoundTy Γ t p)
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ) {m} (H : Interp Δ Γ t σ ρ m) : m.2 = .bot := by
  have hΔ := hAdm.ctx
  obtain ⟨a, ha, hty⟩ := ht.approx hAdm H
  obtain ⟨b, hb, htya⟩ := hp.approx hAdm ha
  rcases TShape.le_prop_cases hb.le_sort with hbb | hbb
  · -- the type's type is `⊥`, so everything below it collapses outright
    exact hty.bot_r hΔ (htya.bot_r hΔ hbb)
  · -- the type is a proposition, so its inhabitants are `⊥`
    exact hty.proofIrrel hΔ (htya.sort_level hbb (k' := 0))

/-- Soundness for a congruence whose two sides both collapse to `⊥` at
every stage.  `sound_of_bot`, with the collapse allowed to depend on the
stage — which is what proof irrelevance needs, since the collapse is a
consequence of typing rather than of the term's shape. -/
theorem sound_of_bot_at {Γ : List VExpr} {t t' A : VExpr}
    (hty : TypedAt Γ t A)
    (h : ∀ {Δ : List VExpr} {σ ρ}, Adm Δ Γ σ ρ →
      ∀ {m}, Interp Δ Γ t σ ρ m → m.2 = .bot)
    (h' : ∀ {Δ : List VExpr} {σ ρ}, Adm Δ Γ σ ρ →
      ∀ {m}, Interp Δ Γ t' σ ρ m → m.2 = .bot) :
    SoundEq Γ t t' ∧ TypedAt Γ t A :=
  ⟨fun _ _ _ hA _ => ⟨fun hm => .of_bot (h hA hm), fun hm => .of_bot (h' hA hm)⟩, hty⟩

/-- When every approximant is `⊥` there is nothing to saturate: `⊥` is
hereditarily typed at `⊥`, which approximates every type. -/
theorem SoundTy.of_bot {Γ : List VExpr} {t A : VExpr}
    (h : ∀ {Δ : List VExpr} {σ ρ}, Adm Δ Γ σ ρ →
      ∀ {m}, Interp Δ Γ t σ ρ m → m.2 = .bot) :
    SoundTy Γ t A := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨n, s'⟩ := m
  have hb : s' = .bot := h hAdm hm
  subst hb
  exact ⟨_, .bot, hm, .refl hm.wf, .bot, TShape.Named.bot (n := n) (.bot (.bot (.sort rfl))), .bot⟩

/-! ## Atoms

A sort is interpreted by the shapes below one fixed shape, so both conclusions come from three facts about that shape
and its type: everything is below it, the type has a canonical
interpretation, and the shape is typed at it.  No case analysis on the
approximant is needed — `mono_l` brings the canonical typing down to it. -/

theorem sound_atom {Γ : List VExpr} {t A : VExpr} {s a : TShape}
    (hle : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.LE Δ s)
    (ha : ∀ {Δ Γ' σ ρ}, Interp Δ Γ' A σ ρ a)
    (hsa : ∀ {Δ : List VExpr}, s.HasType Δ a) :
    SoundEq Γ t t ∧ TypedAt Γ t A :=
  ⟨fun _ _ _ _ _ => .rfl, fun _ _ _ hAdm _ hm => ⟨a, ha, hsa.mono_l hAdm.ctx (hle hm)⟩⟩

/-- `SoundTy` at a sort, as a typing of the approximant *itself*.

`SoundTy` only says that an approximant is *below* a typed shape, and the
step that brings the typing back down is `mono_l`.  `mono_r`
first moves the type from whatever approximates the sort up to the sort
itself, along `Interp.le_sort`. -/
theorem SoundTy.hasType {Γ : List VExpr} {A : VExpr} {u : VLevel} (h : SoundTy Γ A (.sort u))
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {b : TShape} (hb : Interp Δ Γ A σ ρ b) : b.HasType Δ (.sort (Univ.mk u)) := by
  have hΔ := hAdm.ctx
  have ⟨a, ha, hty⟩ := h.approx hAdm hb
  exact hty.mono_r hΔ _ ha.le_sort (.sort rfl)

/-- `SoundTy` at a sort, as the `Adm.cons` field wants it: every
approximant of `A` is a *type*.  `cumul` moves the sort up to `.type`. -/
theorem SoundTy.isType {Γ : List VExpr} {A : VExpr} {u : VLevel} (h : SoundTy Γ A (.sort u))
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {b : TShape} (hb : Interp Δ Γ A σ ρ b) : b.HasType Δ .type :=
  (h.hasType hAdm hb).cumul rfl (Bool.le_true' _)

/-- `SoundTy`'s two halves as the predicates `Interp.lean` states them:
`VExpr.Pinned`'s conditions are these, at the subterm they belong to. -/
theorem SoundTy.typedAt {Γ : List VExpr} {t A : VExpr} (h : SoundTy Γ t A) :
    TypedAt Γ t A := by
  intro _ _ _ hAdm _ hm; exact h.approx hAdm hm

theorem SoundTy.isTypeAt {Γ : List VExpr} {A : VExpr} {u : VLevel}
    (h : SoundTy Γ A (.sort u)) (hA : Γ ⊢ A : .sort u) : IsTypeAt Γ A := by
  refine ⟨?_, h.codeAt, u, hA, h.typedAt⟩
  intro _ _ _ hAdm _ hb
  exact ⟨.type, .sort', h.isType hAdm hb⟩

/-! ### The canonical valuation at a single substitution

`Interp.to_substTerm` returns *some* valuation approximating `θ`, and
`SoundTy` is read at admissible ones — so to use a subterm's `SoundTy`
after a substitution one needs the returned valuation to be admissible,
which it need not be (admissibility is not upward closed).

At a **single** substitution it is, and the valuation is canonical: the
source valuation with the argument's approximant pushed on.  This is the
depth-0 case of the original's `SingleSubstitution`, and it is the level
`Interp.inst` itself works at. -/

/-- The valuation `to_substTerm` returns at `Subst.one a` is below the
canonical `ρ.push (ρ' 0)`, which approximates `one a` and is admissible.
No join is needed and nothing grows: slot `0` is already an approximant
of `a`, so `SoundTy a A` types it, and the type `A` lives *below* the
substituted variable, so its own approximant does not move. -/
theorem Valuation.Approx.canon_one {Γ Δ : List VExpr} {A a : VExpr} {u : VLevel} {σ ρ ρ'}
    (hΓ : ⊢ Γ) (hAdm : Adm Δ Γ σ ρ)
    (hAt : Γ ⊢ A : .sort u) (hat : Γ ⊢ a : A) (hadom : SoundTy Γ a A)
    (hρ' : ρ.Approx Δ Γ (A :: Γ) (.one a) σ ρ') :
    ∃ x, ρ'.LE Δ (A :: Γ) (ρ.push x) ∧
      ρ.Approx Δ Γ (A :: Γ) (.one a) σ (ρ.push x) ∧
      Adm Δ (A :: Γ) ((Subst.one a).comp σ) (ρ.push x) := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ Γ := hAdm.wf
  -- the slot is the argument's approximant, enlarged until it is
  -- hereditarily typed — which is all the extended stage asks of it
  obtain ⟨x, α, hx, hlex, hα, hNV, hαc⟩ := hadom hAdm (hρ' .zero)
  refine ⟨x, fun {_ _} hlk => ?_, fun {_ _} hlk => ?_, ?_⟩
  · cases hlk with
    | zero => exact hlex
    | succ hlk => exact Interp.le_bvar (Γ := Γ) (σ := σ) (ρ := ρ) (hρ' (.succ hlk))
  · cases hlk with
    | zero => exact hx
    | succ hlk => exact .bvar hlk (.refl (hwρ hlk))
  · rw [Subst.one_comp]
    exact hAdm.cons (.cons W hAt (hat.Lsubst hΔ W)) hΓ hα ⟨hNV, hαc⟩

/-- `canon_one` packaged as `Subst.Saturates`: a single substitution
saturates, which is the hypothesis `Interp.to_substTerm` reads its
clause conditions under. -/
theorem _root_.Lean4Lean.VExpr.Subst.Saturates.one {Γ Δ : List VExpr} {A a : VExpr} {u : VLevel} {σ ρ}
    (hΓ : ⊢ Γ) (hAdm : Adm Δ Γ σ ρ)
    (hAt : Γ ⊢ A : .sort u) (hat : Γ ⊢ a : A) (hadom : SoundTy Γ a A) :
    (Subst.one a).Saturates Δ (A :: Γ) Γ σ ρ := fun _ hρ' =>
  let ⟨_, h⟩ := hρ'.canon_one hΓ hAdm hAt hat hadom; ⟨_, h⟩

/-- The single-substitution form, which is what `beta` uses: `b[a]` at
stage `σ` is `b` at the stage extended by `a[σ]`, under the valuation
extended by an approximant of `a`.  `popl27`'s `LE_Interp.inst`. -/
theorem Interp.inst {B : VExpr} (hΔ : ⊢ Δ) (hΓ : ⊢ Γ)
    (hA : Γ ⊢ A : .sort u) (hat : Γ ⊢ a : A) (hb : A :: Γ ⊢ b : B)
    (hPin : b.Pinned (A :: Γ)) (Wσ : SubstEq Δ σ σ Γ) (hAdm : Adm Δ Γ σ ρ)
    (hadom : SoundTy Γ a A) (hρ : ρ.WF Δ Γ) :
    Interp Δ Γ (b.inst a) σ ρ m ↔
    ∃ x, Interp Δ (A :: Γ) b ((Subst.one a).comp σ) (ρ.push x) m ∧ Interp Δ Γ a σ ρ x := by
  -- at `θ = one a`: slot `0` holds the argument's approximant and slot
  -- `i+1` the valuation's own; the stage types slot `0` and nothing asks
  -- about the rest
  have hSat := Subst.Saturates.one hΓ hAdm hA hat hadom
  have Wθ : SubstEq Γ (.one a) (.one a) (A :: Γ) := by
    refine .cons ?_ hA ?_
    · simpa [Subst.one] using SubstEq.id hΓ
    · simpa [Subst.one, subst_id] using hat
  refine ⟨fun h => ?_, fun ⟨x, hb', hx⟩ => ?_⟩
  · rw [inst_eq] at h
    obtain ⟨ρ', hb', hs⟩ := to_substTerm (Γ := A :: Γ) hΔ ⟨hΓ, _, hA⟩ hb hPin hΓ Wθ Wσ hAdm hSat h
    refine ⟨ρ' 0, hb'.mono_val hΔ (fun {_ _} hlk => ?_), hs .zero⟩
    cases hlk with
    | zero => exact .refl (hs .zero).wf
    | succ hlk => exact le_bvar (Γ := Γ) (σ := σ) (ρ := ρ) (hs (.succ hlk))
  · rw [inst_eq]
    refine hb'.of_substTerm hΔ hΓ Wθ rfl (fun {_ _} hlk => ?_)
    cases hlk with
    | zero => exact hx
    | succ hlk => exact .bvar hlk (.refl (hρ hlk))

theorem sound_forallE_typedAt {Γ : List VExpr} {A B : VExpr} {u v : VLevel}
    (ihAd : SoundTy Γ A (.sort u)) (ihB : SoundTy (A :: Γ) B (.sort v))
    (hAty : Γ ⊢ A : .sort u) :
    TypedAt Γ (.forallE A B) (.sort (.imax u v)) := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  cases hm with
  | bot => exact ⟨_, .sort', .bot (.sort rfl)⟩
  | forallE hA hd hwf hNV hbody hle
  refine ⟨_, .sort', TShape.HasType.mono_l hΔ ?_ hle⟩
  -- the domain half is now the constructor's own premise; only the
  -- codomain runs an induction hypothesis
  refine .forallE hd (fun e he => ?_) hwf
  -- the codomain, at the stage extended by the entry's label: the
  -- entry's own data is exactly what `Adm.cons` and `SubstEq.cons` ask for
  have hwe := hwf.2.2.2.1.1 e he
  have W' : SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A :: Γ) := .cons W hAty hwe.2.1
  have hAdm' : Adm Δ (A :: Γ) (σ.cons e.tm) (ρ.push e.inp.T) :=
    .cons hAdm W' W.wf hA ⟨hNV e he, ihAd.codeAt hAdm hA⟩
  exact (ihB.hasType hAdm' (hbody e he)).sort_rel rfl rfl

/-- One direction of the `SoundEq` half of `forallEDF`.

A Π-shape carries the *syntax* `(A[σ], B[σ.lift])` as its label, so the
two sides of the congruence do not produce the same shapes on the nose --
`⟦∀ A B⟧` is built over one label and `⟦∀ A' B'⟧` over another.  What
saves the statement is that `Shape.LE` compares labels up to definitional
equality: the two Π-shapes are `≈`-equivalent, and an approximant of one
is an approximant of the other by `LE.trans` alone.  Everything else in
the constructor -- the domain shape, the graph, the `HasDom` premises --
is reused verbatim.

The context of the body's interpretation changes from `A :: Γ` to
`A' :: Γ`, and that is free: `Interp` never looks at its context index
(`Interp.ctx`).  It is the *stage* that carries the content, and the
stage is untouched. -/
theorem sound_forallE_eq_of {Γ : List VExpr} {A A' B B' : VExpr} {u v : VLevel}
    (hAA' : Γ ⊢ A ≡ A' : .sort u) (hBB' : A :: Γ ⊢ B ≡ B' : .sort v)
    (ihA : SoundEq Γ A A') (ihAtyD : SoundTy Γ A (.sort u))
    (ihB : SoundEq (A :: Γ) B B')
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m : TShape} (H : Interp Δ Γ (.forallE A B) σ ρ m) :
    Interp Δ Γ (.forallE A' B') σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hAσ := hAA'.Lsubst hΔ W
  have hΔA : ⊢ A.subst σ :: Δ := ⟨hΔ, _, hAσ.hasType.1⟩
  have hBσ := hBB'.Lsubst hΔA (W.lift hAA'.hasType.1)
  have hΓA' : ⊢ (A' :: Γ) := ⟨W.wf, _, hAA'.hasType.2⟩
  cases H with
  | bot => exact .bot
  | forallE hA hd hwf hNV hbody hle hAt hBt
  refine .forallE ((ihA hAdm).1 hA) hd ?_ hNV (fun e he => ?_) ?_ ⟨u, hAA'.hasType.2⟩ ⟨v, ?_⟩
  · refine ⟨⟨_, hAσ.hasType.2⟩, ⟨_, (hAσ.LdefeqDF_l hBσ).hasType.2⟩, ?_, ?_, trivial⟩
    · exact hwf.2.2.1.conv (.step hAσ.symm)
    refine ShapeFun.WF.name ((ShapeFun.WF.forget hwf.2.2.2.1).retype (.step hAσ)) fun e he => ?_
    refine (hwf.2.2.2.1.canon e he).conv
      (.step (u := v) (VEnv.IsDefEq.LinstDF hΔ (hAσ.LdefeqDF_l hBσ).symm ?_))
    exact hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1
  · -- the body, at the stage extended by the entry's label
    have hwe := hwf.2.2.2.1.1 e he
    have W' : SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A :: Γ) := .cons W hAA'.hasType.1 hwe.2.1
    have hAdm' : Adm Δ (A :: Γ) (σ.cons e.tm) (ρ.push e.inp.T) :=
      .cons hAdm W' W.wf hA ⟨hNV e he, ihAtyD.codeAt hAdm hA⟩
    exact ((ihB hAdm').1 (hbody e he)).ctx hΓA' (.defeqHead W.wf hAA') Lookup.cons_head
  · refine hle.trans hΔ (TShape.LE.T.2 ⟨⟨.step hAσ, .step hBσ⟩, ?_, ?_, hwf.2.2.1, hwf.2.2.2.1.canon⟩)
    · exact .refl hwf.2.2.1.forget
    · exact .refl hwf.2.2.2.1.forget
  · exact VEnv.IsDefEq.ctx_id hΓA' (.defeqHead W.wf hAA') hBB'.hasType.2

/-- The `SoundEq` half of `forallEDF`: the two Π-types have the same
approximants at every stage.

Both directions are the same argument, run on the mirrored data -- which
is exactly why the rule carries its codomain premise twice, once over
each domain.  Without the `A' :: Γ` copy the backward direction would
have no induction hypothesis to run. -/
theorem sound_forallE_eq {Γ : List VExpr} {A A' B B' : VExpr} {u v : VLevel}
    (hAA' : Γ ⊢ A ≡ A' : .sort u)
    (hB : A :: Γ ⊢ B ≡ B' : .sort v) (hB' : A' :: Γ ⊢ B ≡ B' : .sort v)
    (ihA : SoundEq Γ A A') (ihAtyD : SoundTy Γ A (.sort u))
    (ihB : SoundEq (A :: Γ) B B') (ihB' : SoundEq (A' :: Γ) B B') :
    SoundEq Γ (.forallE A B) (.forallE A' B') := by
  intro Δ σ ρ hAdm m
  exact ⟨sound_forallE_eq_of hAA' hB ihA ihAtyD ihB hAdm,
    sound_forallE_eq_of hAA'.symm hB'.symm ihA.symm (ihAtyD.of_eq hAA' ihA) ihB'.symm hAdm⟩

/-- **A forallE-type names itself**: its labels are its own, its domain
is an approximant of `A`, and its codomain entries are approximants of `B`
at stages extended by their labels, each of which names itself by its
own saturation. -/
theorem CodeAt.forallE {Γ : List VExpr} {A B : VExpr} {u v : VLevel}
    (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) :
    CodeAt Γ (.forallE A B) := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  cases hm with | bot => exact .bot | forallE hA hd hwf hNV hbody hle
  exact TShape.WF.mono hΔ hle
    ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
      .step ((VEnv.IsDefEq.forallEDF hAty hB).Lsubst hΔ W)⟩

/-! ## λ

The λ analogue of the Π case above, with the domain *label* in place of
the Π label and the body in place of the codomain.  The one structural
difference is that the λ-shape's domain shape is not part of the shape:
`Interp.lam`'s `d` is a `TShape` beside it, so the join of the two `d`s
needs no level bookkeeping. -/

/-! ### Choosing a code for every entry

The λ's own typing is built from the *bodies'* types: one code per entry
of the graph, each an approximant of `B` at that entry's slot.  The
soundness hypothesis delivers them one at a time (`∃ c, …`), so they have
to be collected into a list — and then brought to one level, since a
graph is a list at one level.  These two utilities are that, and nothing
about this model. -/

/-- The maximum of a list of levels, above a floor. -/
def levelMax {α : Type _} (f : α → Nat) (k : Nat) : List α → Nat
  | [] => k
  | e :: g => max (f e) (levelMax f k g)

theorem le_levelMax {α : Type _} {f : α → Nat} {k : Nat} {g : List α} : k ≤ levelMax f k g := by
  induction g with | nil => exact Nat.le_refl _ | cons _ g ih
  exact Nat.le_trans ih (Nat.le_max_right ..)

theorem mem_le_levelMax {α : Type _} {f : α → Nat} {k : Nat} {g : List α} {e} (he : e ∈ g) :
    f e ≤ levelMax f k g := by
  induction g with | nil => cases he | cons _ g ih
  rcases List.mem_cons.1 he with h | h
  · exact h ▸ Nat.le_max_left ..
  · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- **A graph of a family's values is coherent.**  Two entries whose
labels become definitionally equal at a later stage name one slot of the
family, their inputs join there, and the family's directedness puts both
values under one shape — the λ case's cross-pair argument, with the
*codomain* in place of the body.  It is what makes the Π-shape
built below well formed. -/
theorem graph_coherent {Γ Δ : List VExpr} {A C t : VExpr} {σ ρ} {u : VLevel}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ t : C) (W : SubstEq Δ σ σ Γ)
    (hwρ : Valuation.WF Δ Γ ρ) {k} {f : ShapeFun k}
    (hent : ∀ e ∈ f, Shape.WF Δ e.inp)
    (hbody : ∀ e ∈ f, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) :
    f.Compat Shape.Compat Δ (A.subst σ) f := by
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have ihBdir := (hB.dir hΓA).1
  intro e he e' he' Θ τ hΘ Wτ hlabq hin
  have Wc : SubstEq Θ (σ.comp τ) (σ.comp τ) Γ := Wτ.comp hΘ W
  have hwρτ : Valuation.WF Θ Γ (ρ.subst τ) := Valuation.WF.subst hΘ Wτ hwρ
  have hwx₁ : TShape.WF Θ (Shape.T (e.inp.subst τ)) := Shape.WF.subst hΘ Wτ (hent e he)
  have hwx₂ : TShape.WF Θ (Shape.T (e'.inp.subst τ)) := Shape.WF.subst hΘ Wτ (hent e' he')
  have hcx : TShape.Compat Θ (Shape.T (e.inp.subst τ)) (Shape.T (e'.inp.subst τ)) :=
    TShape.Compat.T.2 hin
  have hwxj := hwx₁.join hΘ hcx hwx₂
  have ⟨hjx₁, hjx₂⟩ := TShape.le_join hΘ hwx₁ hwx₂ hcx
  -- the label equation puts the two bodies at one stage
  have heq : Θ ⊢ e'.tm.subst τ ≡ e.tm.subst τ : (A.subst σ).subst τ := hlabq.2.symm
  rw [subst_subst] at heq
  have Wcons : SubstEq Θ ((σ.comp τ).cons (e'.tm.subst τ))
      ((σ.comp τ).cons (e.tm.subst τ)) (A :: Γ) := .cons Wc hAty heq
  have Wdiag : SubstEq Θ ((σ.comp τ).cons (e.tm.subst τ))
      ((σ.comp τ).cons (e.tm.subst τ)) (A :: Γ) := .cons Wc hAty heq.hasType.2
  have hb₁ := (hbody e he).subst hΘ Wτ
  have hb₂0 := (hbody e' he').subst hΘ Wτ
  rw [Subst.cons_comp, Valuation.subst_push] at hb₁ hb₂0
  have hb₂ := VEnv.IsDefEq.stage hΓA hB hΘ Wcons hb₂0
  have hb₁' := hb₁.mono_val hΘ (Valuation.LE.push.2 ⟨Valuation.LE.refl hwρτ, hjx₁⟩)
  have hb₂' := hb₂.mono_val hΘ (Valuation.LE.push.2 ⟨Valuation.LE.refl hwρτ, hjx₂⟩)
  obtain ⟨_, _, _, hs₁, hs₂⟩ := ihBdir hΘ Wdiag (hwρτ.push hwxj) hb₁' hb₂'
  exact TShape.Compat.T.1 (TShape.Compat.of_common_upper hΘ (by assumption) hs₁ hs₂)

/-- Each entry of a λ-approximant is an admissible stage: its label is
typed at the domain, and the slot it opens is hereditarily typed there
because `Interp.lam` demands that. -/
theorem lam_stage {Γ Δ : List VExpr} {A : VExpr} {u : VLevel} {σ ρ}
    (hAty : Γ ⊢ A : .sort u) (ihAd : SoundTy Γ A (.sort u))
    (hAdm : Adm Δ Γ σ ρ)
    {n} {g : ShapeFun n} {d : TShape} (hA : Interp Δ Γ A σ ρ d)
    (hwf : Shape.WF (n := n+1) Δ (.lam (A.subst σ) g))
    (hNV : ∀ e ∈ g, d.Named Δ e.inp.T e.tm) (e) (he : e ∈ g) :
    SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A :: Γ) ∧
      Adm Δ (A :: Γ) (σ.cons e.tm) (ρ.push e.inp.T) := by
  have W := hAdm.stage
  have hwe := hwf.2.2.1.1 e he
  exact ⟨.cons W hAty hwe.2.1,
    .cons hAdm (.cons W hAty hwe.2.1) W.wf hA ⟨hNV e he, ihAd.codeAt hAdm hA⟩⟩

/-- **The Π-approximant read off a λ-approximant.**  Given a code for
every entry's body, this is the Π-shape whose domain is the λ's own
domain slot and whose codomain graph has one entry per code: it
interprets `Π A B`, it types the λ-shape, and its graph looks up each
entry's code.  `sound_lam_dom` instantiates the codes with the body's
own saturation. -/
theorem lam_pi_code' {Γ Δ : List VExpr} {A B : VExpr} {u v : VLevel} {σ ρ}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v)
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ) (hwρ : ρ.WF Δ Γ)
    {n} {g : ShapeFun n} {d : TShape}
    (hA : Interp Δ Γ A σ ρ d) (hd : d.HasType Δ .type) (hdc : d.WF Δ (A.subst σ))
    (hwf : Shape.WF (n := n+1) Δ (.lam (A.subst σ) g))
    (hNV : ∀ e ∈ g, d.Named Δ e.inp.T e.tm)
    {Q : Entry (Shape n) → TShape → Prop}
    (hQmono : ∀ {e : Entry (Shape n)} {c c' : TShape}, c.LE Δ c' →
      c'.HasType Δ .type → Q e c → Q e c')
    (hcodes : ∀ e ∈ g, ∃ c, Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) c ∧
      e.out.T.HasType Δ c ∧ c.HasType Δ .type ∧ c.WF Δ (B.subst (σ.cons e.tm)) ∧ Q e c) :
    ∃ (k : Nat) (dk : Shape k) (f : ShapeFun k),
      Interp Δ Γ (.forallE A B) σ ρ
        (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) dk f)) ∧
      (Shape.T (n := n+1) (.lam (A.subst σ) g)).HasType Δ
        (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) dk f)) ∧
      TShape.HasType Δ (Shape.T dk) TShape.type ∧
      (∀ e ∈ g, TShape.Named Δ (Shape.T dk) e.inp.T e.tm) ∧
      (∀ e ∈ g, ∃ c, TEvaluates Δ f (A.subst σ) e.tm e.inp.T c ∧
        c.HasType Δ .type ∧ Q e c) ∧
      (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) dk f)).WF Δ
        ((VExpr.forallE A B).subst σ) := by
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  -- the codes, collected and brought to one level
  obtain ⟨g₀, hmap, hall⟩ := List.exists_pairs (β := TShape) hcodes
  obtain ⟨k, hkn, hkd, hkc⟩ : ∃ k, n ≤ k ∧ d.1 ≤ k ∧ ∀ p ∈ g₀, (p.snd : TShape).1 ≤ k :=
    ⟨levelMax (fun p => (p.snd : TShape).1) (max n d.1) g₀,
      Nat.le_trans (Nat.le_max_left ..) le_levelMax,
      Nat.le_trans (Nat.le_max_right ..) le_levelMax,
      fun p hp => mem_le_levelMax (f := fun p => (p.snd : TShape).1) hp⟩
  -- the codomain graph, one entry per entry of the λ's
  obtain ⟨f, hf⟩ : ∃ f : ShapeFun k, ∀ e, e ∈ f ↔ ∃ p ∈ g₀,
      e = ⟨p.1.tm, p.1.inp.lift k, (p.snd : TShape).2.lift k⟩ :=
    ⟨g₀.map fun p => ⟨p.1.tm, p.1.inp.lift k, (p.snd : TShape).2.lift k⟩,
      fun e => by simp [List.mem_map, eq_comm]⟩
  have hg₀g : ∀ p ∈ g₀, p.1 ∈ g := fun p hp => hmap ▸ List.mem_map.2 ⟨p, hp, rfl⟩
  have hpwf : ∀ p ∈ g₀, (p.snd : TShape).WF Δ := fun p hp => (hall p hp).1.wf
  have hdty : TShape.HasType Δ (Shape.T (d.2.lift k)) TShape.type :=
    hd.lift_subject hΔ hkd
  have hdle : d.LE Δ (d.2.lift k).T :=
    TShape.LE.le_lift hΔ (m := d) hkd hd.wf.1
  -- the Π-shape's premises, entry by entry
  have hfent (e) (he : e ∈ f) : TyEq Δ (A.subst σ) (A.subst σ) ∧ Δ ⊢ e.tm : A.subst σ ∧
      e.inp.WF Δ ∧ e.out.WF Δ := by
    obtain ⟨p, hp, rfl⟩ := (hf e).1 he
    have hwe := hwf.2.2.1.1 p.1 (hg₀g p hp)
    exact ⟨hwe.1, hwe.2.1, (Shape.lift_wf hkn).2 hwe.2.2.1,
      (Shape.lift_wf (hkc p hp)).2 (hpwf p hp)⟩
  have hfdom (e) (he : e ∈ f) : TShape.Named Δ (Shape.T (d.2.lift k)) e.inp.T e.tm := by
    obtain ⟨p, hp, rfl⟩ := (hf e).1 he
    exact ((hNV p.1 (hg₀g p hp)).lift_subject hΔ hkn).mono_r hΔ hdle hdty
  have hfbody (e) (he : e ∈ f) :
      Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) e.out.T := by
    obtain ⟨p, hp, rfl⟩ := (hf e).1 he
    have hwe := hwf.2.2.1.1 p.1 (hg₀g p hp)
    refine Interp.mono hΔ (TShape.LE.lift_le hΔ (m := (p.snd : TShape)) (hkc p hp) (hpwf p hp)) ?_
    refine (hall p hp).1.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩)
    exact TShape.LE.le_lift hΔ (m := p.1.inp.T) hkn hwe.2.2.1
  -- so the Π-shape is well formed and interprets `Π A B`
  have hAσ : Δ ⊢ A.subst σ : .sort u := hAty.Lsubst hΔ W
  have hΔA : ⊢ (A.subst σ :: Δ) := ⟨hΔ, _, hAσ⟩
  have hcdPi : (d.2.lift k).WF Δ (A.subst σ) := (Shape.lift_wf hkd).2 hdc
  have hcfPi (e) (he : e ∈ f) : Shape.WF Δ e.out ((B.subst σ.lift).inst e.tm) := by
    obtain ⟨p, hp, rfl⟩ := (hf e).1 he
    have hc := (hall p hp).2.2.2.1
    rw [← inst_lift_cons] at hc
    exact (Shape.lift_wf (hkc p hp)).2 hc
  have hwfPi : Shape.WF (n := k+1) Δ
      (.forallE (A.subst σ) (B.subst σ.lift) (d.2.lift k) f) := by
    refine ⟨⟨u, hAσ⟩, ⟨v, hB.Lsubst hΔA (W.lift hAty)⟩, hcdPi, ?_, trivial⟩
    refine ShapeFun.WF.name ⟨fun e he => hfent e he, ?_⟩ hcfPi
    exact graph_coherent hΓ hAty hB W hwρ (fun e he => (hfent e he).2.2.1) hfbody
  have hPi : Interp Δ Γ (.forallE A B) σ ρ
      (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) (d.2.lift k) f)) := by
    refine .forallE ?_ hdty hwfPi (fun e he => ?_) hfbody (.refl hwfPi) ⟨u, hAty⟩ ⟨v, hB⟩
    · exact hA.mono hΔ (TShape.LE.lift_le hΔ (m := d) hkd hd.wf.1)
    obtain ⟨p, hp, rfl⟩ := (hf e).1 he
    exact hfdom _ he
  -- the typing codes are the Π-entries, so the λ-shape is typed by it
  have hcty (p) (hp : p ∈ g₀) :
      TShape.HasType Δ (Shape.T ((Prod.snd p : TShape).2.lift k)) TShape.type :=
    (hall p hp).2.2.1.lift_subject hΔ (hkc p hp)
  -- each code is looked up in the Π's graph at its own entry
  have hlook (p) (hp : p ∈ g₀) : TEvaluates Δ f (A.subst σ) p.1.tm p.1.inp.T
      ((p.snd : TShape).2.lift k).T := by
    refine .entry _ ((hf _).2 ⟨p, hp, rfl⟩) ⟨hwf.2.2.2, (hwf.2.2.1.1 p.1 (hg₀g p hp)).2.1⟩ ?_
    exact TShape.LE.lift_le hΔ (m := p.1.inp.T) hkn (hwf.2.2.1.1 p.1 (hg₀g p hp)).2.2.1
  refine ⟨k, d.2.lift k, f, hPi, ?_, hdty, fun e he => ?_, fun e he => ?_, ?_⟩
  · refine .lam (g₀ := g₀) hdty (fun e he => ?_) hwf hwfPi (fun e he => ?_) (fun e he => ?_)
      (fun p hp => ?_) (fun p hp => (hall p hp).2.1) (.refl hAσ)
    · -- the Π-entries are types
      obtain ⟨p, hp, rfl⟩ := (hf e).1 he
      exact hcty p hp
    · -- the generator's entries are well formed
      rw [hmap] at he
      exact ⟨(hwf.2.2.1.1 e he).2.2.1, (hwf.2.2.1.1 e he).2.2.2⟩
    · -- every entry of `g` is covered by the generator, namely by itself
      rw [hmap]
      exact .refl hwf.2.2.1 e he
    · -- and each generator code is the Π-entry built from it
      refine .lower ?_ (hlook p hp)
      exact TShape.LE.le_lift hΔ (m := (p.snd : TShape)) (hkc p hp) (hpwf p hp)
  · -- the inputs are hereditarily typed at the lifted domain, and named
    exact (hNV e he).mono_r hΔ hdle hdty
  · -- and the code of each entry is looked up at it
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ g₀, p.1 = e := by
      rw [← hmap, List.mem_map] at he
      obtain ⟨p, hp, heq⟩ := he
      exact ⟨p, hp, heq⟩
    refine ⟨_, hlook p hp, hcty p hp, hQmono ?_ (hcty p hp) (hall p hp).2.2.2.2⟩
    exact TShape.LE.le_lift hΔ (m := (p.snd : TShape)) (hkc p hp) (hpwf p hp)
  · -- the Π-code names `Π A B`: its labels are the type's, its domain is
    -- an approximant of `A`, and its codomain entries approximate `B`
    exact ⟨hwfPi.1, hwfPi.2.1, hwfPi.2.2.1, hwfPi.2.2.2.1,
      .step ((VEnv.IsDefEq.forallEDF hAty hB).Lsubst hΔ W)⟩


theorem lam_pi_code {Γ Δ : List VExpr} {A B : VExpr} {u v : VLevel} {σ ρ}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) (ihAd : SoundTy Γ A (.sort u))
    (ihBty : SoundTy (A :: Γ) B (.sort v))
    (hAdm : Adm Δ Γ σ ρ)
    {n} {g : ShapeFun n} {d : TShape}
    (hA : Interp Δ Γ A σ ρ d) (hd : d.HasType Δ .type)
    (hwf : Shape.WF (n := n+1) Δ (.lam (A.subst σ) g))
    (hNV : ∀ e ∈ g, d.Named Δ e.inp.T e.tm)
    {Q : Entry (Shape n) → TShape → Prop}
    (hQmono : ∀ {e : Entry (Shape n)} {c c' : TShape}, c.LE Δ c' →
      c'.HasType Δ .type → Q e c → Q e c')
    (hcodes : ∀ e ∈ g, ∃ c, Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) c ∧
      e.out.T.HasType Δ c ∧ Q e c) :
    ∃ (k : Nat) (dk : Shape k) (f : ShapeFun k),
      Interp Δ Γ (.forallE A B) σ ρ
        (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) dk f)) ∧
      (Shape.T (n := n+1) (.lam (A.subst σ) g)).HasType Δ
        (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) dk f)) ∧
      TShape.HasType Δ (Shape.T dk) TShape.type ∧
      (∀ e ∈ g, TShape.Named Δ (Shape.T dk) e.inp.T e.tm) ∧
      (∀ e ∈ g, ∃ c, TEvaluates Δ f (A.subst σ) e.tm e.inp.T c ∧
        c.HasType Δ .type ∧ Q e c) ∧
      (Shape.T (n := k+1) (.forallE (A.subst σ) (B.subst σ.lift) dk f)).WF Δ
        ((VExpr.forallE A B).subst σ) := by
  have hstage := lam_stage hAty ihAd hAdm hA hwf hNV
  refine lam_pi_code' hΓ hAty hB hAdm.ctx hAdm.stage hAdm.wf hA hd (ihAd.codeAt hAdm hA) hwf hNV
    hQmono fun e he => ?_
  obtain ⟨c, hc, hty, hq⟩ := hcodes e he
  exact ⟨c, hc, hty, ihBty.isType (hstage e he).2 hc, ihBty.codeAt (hstage e he).2 hc, hq⟩

/-- **Saturation at a λ.**  The body's own saturation enlarges every
entry's output to a hereditarily typed one -- the enlarged graph is
still a λ-approximant, by the same coherence argument (`graph_coherent`)
that `Interp.lam` wanted in the first place -- and then the codomain
codes of `lam_pi_code` are exactly codes `Named` asks for. -/
theorem sound_lam_dom {Γ : List VExpr} {A B b : VExpr} {u v : VLevel}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v)
    (hb : A :: Γ ⊢ b : B) (ihAd : SoundTy Γ A (.sort u))
    (ihBty : SoundTy (A :: Γ) B (.sort v))
    (ihbdom : SoundTy (A :: Γ) b B) :
    SoundTy Γ (.lam A b) (.forallE A B) := by
  have ihBc := ihBty.codeAt
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have ihbdir := (hb.dir hΓA).1
  have ihBdir := (hB.dir hΓA).1
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  cases hm with
  | bot =>
    exact ⟨.bot, .bot, .bot, TShape.bot_le' rfl, .bot, .bot (.bot (.bot (.sort rfl))), .bot⟩
  | @lam _ _ _ _ n g d _ _ hA hd hwf hNV hbody hle hAt
  have hstage := lam_stage hAty ihAd hAdm hA hwf hNV
  -- saturate every body, and bring the enlarged outputs to one level
  obtain ⟨gs, hmap, hall⟩ := List.exists_pairs (β := TShape × TShape)
    (P := fun (e : Entry (Shape n)) (p : TShape × TShape) =>
      Interp Δ (A :: Γ) b (σ.cons e.tm) (ρ.push e.inp.T) p.1 ∧
      e.out.T.LE Δ p.1 ∧
      Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) p.2 ∧
      p.2.Named Δ p.1 (b.subst (σ.cons e.tm)) ∧
      p.2.WF Δ (B.subst (σ.cons e.tm)))
    (fun e he => by
      obtain ⟨m', c, hm', hle', hc, hNV, hcc⟩ := ihbdom (hstage e he).2 (hbody e he)
      exact ⟨(m', c), hm', hle', hc, hNV, hcc⟩)
  -- the enlarged graph, at one level
  obtain ⟨k, hkn, hkc⟩ : ∃ k, n ≤ k ∧ ∀ p ∈ gs, ((Prod.snd p).1 : TShape).1 ≤ k :=
    ⟨levelMax (fun p => ((Prod.snd p).1 : TShape).1) n gs, le_levelMax,
      fun p hp => mem_le_levelMax (f := fun p => ((Prod.snd p).1 : TShape).1) hp⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ShapeFun k, ∀ e, e ∈ g' ↔ ∃ p ∈ gs,
      e = ⟨p.1.tm, p.1.inp.lift k, ((Prod.snd p).1 : TShape).2.lift k⟩ :=
    ⟨gs.map fun p => ⟨p.1.tm, p.1.inp.lift k, ((Prod.snd p).1 : TShape).2.lift k⟩,
      fun e => by simp [List.mem_map, eq_comm]⟩
  have hgsg : ∀ p ∈ gs, p.1 ∈ g := fun p hp => hmap ▸ List.mem_map.2 ⟨p, hp, rfl⟩
  have hswf : ∀ p ∈ gs, TShape.WF Δ ((Prod.snd p).1 : TShape) := fun p hp => (hall p hp).1.wf
  -- its entries are well formed, and still carry information
  have hent' (e) (he : e ∈ g') : TyEq Δ (A.subst σ) (A.subst σ) ∧ Δ ⊢ e.tm : A.subst σ ∧
      e.inp.WF Δ ∧ e.out.WF Δ := by
    obtain ⟨p, hp, rfl⟩ := (hg' e).1 he
    have hwe := hwf.2.2.1.1 p.1 (hgsg p hp)
    exact ⟨hwe.1, hwe.2.1, (Shape.lift_wf hkn).2 hwe.2.2.1,
      (Shape.lift_wf (hkc p hp)).2 (hswf p hp)⟩
  have hbody' (e) (he : e ∈ g') :
      Interp Δ (A :: Γ) b (σ.cons e.tm) (ρ.push e.inp.T) e.out.T := by
    obtain ⟨p, hp, rfl⟩ := (hg' e).1 he
    have hwe := hwf.2.2.1.1 p.1 (hgsg p hp)
    refine Interp.mono hΔ
      (TShape.LE.lift_le hΔ (m := ((Prod.snd p).1 : TShape)) (hkc p hp) (hswf p hp)) ?_
    refine (hall p hp).1.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩)
    exact TShape.LE.le_lift hΔ (m := p.1.inp.T) hkn hwe.2.2.1
  have hnotbot (e) (he : e ∈ g') : ¬ e.out.IsBot := by
    obtain ⟨p, hp, rfl⟩ := (hg' e).1 he
    intro hbot
    refine hwf.2.1 p.1 (hgsg p hp) ?_
    have : ((Prod.snd p).1 : TShape).2 = Shape.bot :=
      (hswf p hp).eq_bot_of_isBot ((Shape.lift_isBot (hkc p hp)).1 hbot)
    have hbb : p.1.out = Shape.bot := TShape.le_bot hΔ this (hall p hp).2.1
    exact hbb ▸ Shape.isBot_bot
  have hwf' : Shape.WF (n := k+1) Δ (.lam (A.subst σ) g') := by
    have hcoh := graph_coherent hΓ hAty hb W hwρ (fun e he => (hent' e he).2.2.1) hbody'
    refine ⟨?_, hnotbot, ⟨hent', hcoh⟩, hwf.2.2.2⟩
    intro hnil
    refine hwf.1 ?_
    rw [← hmap]
    have : gs = [] := by
      cases hgs : gs with | nil => rfl | cons q qs
      subst hnil
      cases (hg' _).2 ⟨q, by simp [hgs], rfl⟩
    simp [this]
  -- the enlarged λ-shape is still an approximant of the λ
  have hlamI : Interp Δ Γ (.lam A b) σ ρ (Shape.T (n := k+1) (.lam (A.subst σ) g')) := by
    refine .lam hA hd hwf' (fun e he => ?_) hbody' (.refl (TShape.WF.T.2 hwf')) hAt
    obtain ⟨p, hp, rfl⟩ := (hg' e).1 he
    exact (hNV p.1 (hgsg p hp)).lift_subject hΔ hkn
  -- and it dominates the given one: same entries, bigger outputs
  have hlamle : (Shape.T (n := n+1) (.lam (A.subst σ) g)).LE Δ
      (Shape.T (n := k+1) (.lam (A.subst σ) g')) := by
    refine (TShape.LE.def hΔ (k := k+1) (Nat.succ_le_succ hkn) (Nat.le_refl _)).2 ?_
    show Shape.LE Δ (.lam (A.subst σ) (ShapeFun.lift (Shape.lift k) g))
      (.lam (A.subst σ) (ShapeFun.lift (Shape.lift k) g'))
    rw [show ShapeFun.lift (Shape.lift k) g' = g' from by simp [ShapeFun.lift, Shape.lift_self]]
    have hwfl : Shape.WF (n := k+1) Δ (.lam (A.subst σ) (ShapeFun.lift (Shape.lift k) g)) :=
      (Shape.lift_wf (Nat.succ_le_succ hkn)).2 hwf
    refine ⟨⟨fun e he => ?_, hwfl.2.2.1, hwf'.2.2.1⟩, hwfl.1, hwfl.2.1,
      (.step (hAty.Lsubst hΔ W)), hwfl.2.2.2⟩
    -- every lifted entry is covered by its enlarged copy
    obtain ⟨q, hq, rfl⟩ := ShapeFun.mem_lift.1 he
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ gs, p.1 = q := by
      rw [← hmap, List.mem_map] at hq
      obtain ⟨p, hp, heq⟩ := hq
      exact ⟨p, hp, heq⟩
    have hlo := TShape.LE.def_mp (a := p.1.out.T) (b := ((Prod.snd p).1 : TShape)) hkn (hkc p hp)
      (hall p hp).2.1
    refine .lower hlo (.entry _ ((hg' _).2 ⟨p, hp, rfl⟩) ⟨hwf.2.2.2, ?_⟩ ?_)
    · exact (hwf.2.2.1.1 p.1 (hgsg p hp)).2.1
    exact .refl ((Shape.lift_wf hkn).2 (hwf.2.2.1.1 p.1 (hgsg p hp)).2.2.1)
  -- the Π-approximant, with the saturation's codes
  have hNV' (e) (he : e ∈ g') : TShape.Named Δ d e.inp.T e.tm := by
    obtain ⟨p, hp, rfl⟩ := (hg' e).1 he
    exact (hNV p.1 (hgsg p hp)).lift_subject hΔ hkn
  obtain ⟨kP, dP, f, hPi, hty, hdtyP, hinP, hcodes, hcanPi⟩ :=
    lam_pi_code (Q := fun e c => TShape.Named Δ c e.out.T (VExpr.app ((VExpr.lam A b).subst σ) e.tm))
      hΓ hAty hB ihAd ihBty hAdm hA hd hwf' hNV' (fun hle' hty' hQ => hQ.mono_r hΔ hle' hty')
      fun e he => by
        obtain ⟨p, hp, rfl⟩ := (hg' e).1 he
        refine ⟨p.snd.2, ?_, ?_, ?_⟩
        · refine (hall p hp).2.2.1.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩)
          exact TShape.LE.le_lift hΔ (m := p.1.inp.T) hkn (hwf.2.2.1.1 p.1 (hgsg p hp)).2.2.1
        · exact (hall p hp).2.2.2.1.hasType.mono_l hΔ
            (TShape.LE.lift_le hΔ (m := ((Prod.snd p).1 : TShape)) (hkc p hp) (hswf p hp))
        · have hAσ : Δ ⊢ A.subst σ : .sort u := hAty.Lsubst hΔ W
          have hbσ : A.subst σ :: Δ ⊢ b.subst σ.lift : B.subst σ.lift :=
            hb.Lsubst (Θ := A.subst σ :: Δ) ⟨hΔ, _, hAσ⟩ (W.lift hAty)
          have htm : Δ ⊢ p.1.tm : A.subst σ := (hwf.2.2.1.1 p.1 (hgsg p hp)).2.1
          have hβ := VEnv.IsDefEq.beta hbσ htm
          rw [inst_lift_cons, inst_lift_cons] at hβ
          have := (hall p hp).2.2.2.1.defeq hΔ (hall p hp).2.2.2.2 hβ.symm
          exact this.lift_subject hΔ (hkc p hp)
  -- and the codes, entry by entry, are what `Named` asks for
  obtain ⟨cs₀, hcsmap, hcsall⟩ := List.exists_pairs (β := TShape)
    (P := fun (e : Entry (Shape k)) (c : TShape) =>
      TEvaluates Δ f (A.subst σ) e.tm e.inp.T c ∧
        TShape.Named Δ c e.out.T (VExpr.app ((VExpr.lam A b).subst σ) e.tm))
    (fun e he => by
      obtain ⟨c, hc, _, hdc⟩ := hcodes e he
      exact ⟨c, hc, hdc⟩)
  have hcsg : ∀ p ∈ cs₀, p.1 ∈ g' := fun p hp => hcsmap ▸ List.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨Shape.T (n := k+1) (.lam (A.subst σ) g'), _, hlamI, hle.trans hΔ hlamle, hPi, ?_, hcanPi⟩
  refine .pi (cs := cs₀.map fun p => ((⟨p.1.tm, p.1.inp.T, p.1.out.T⟩ : Entry TShape), p.2)) hty ?_
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · show g'.map (fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) = _
    rw [← hcsmap]
    simp [List.map_map, Function.comp_def]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hinP q.1 (hcsg q hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hcsall q hq).1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hcsall q hq).2

/-- One direction of the `SoundEq` half of `lamDF`.

A λ-shape carries only its *domain* label, so the two sides differ in
that one term — and `Shape.LE` compares it up to definitional equality,
so one λ-shape is below the other with the same graph.  The bodies move
by their own `SoundEq` at each entry's stage (which is unchanged: the
stage term is the entry's label, not the binder's annotation) and then
`Interp.ctx` for the context whose head changed. -/
theorem sound_lam_eq_of {Γ : List VExpr} {A A' b b' : VExpr} {u : VLevel}
    (hAA' : Γ ⊢ A ≡ A' : .sort u)
    (ihA : SoundEq Γ A A') (ihAd : SoundTy Γ A (.sort u))
    (ihb : SoundEq (A :: Γ) b b')
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m : TShape} (H : Interp Δ Γ (.lam A b) σ ρ m) :
    Interp Δ Γ (.lam A' b') σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hAσ : TyEq Δ (A.subst σ) (A'.subst σ) := (.step (hAA'.Lsubst hΔ W))
  cases H with | bot => exact .bot | @lam _ _ _ _ _ _ _ _ _ hA hd hwf hNV hbody hle
  have hwf' : (Shape.lam (A'.subst σ) _).WF Δ :=
    ⟨hwf.1, hwf.2.1, hwf.2.2.1.retype hAσ, hAσ.refl_r⟩
  refine .lam ((ihA hAdm).1 hA) hd hwf' hNV (fun e he => ?_) ?_ ⟨u, hAA'.hasType.2⟩
  · -- the body, at the stage extended by the entry's label
    have hwe := hwf.2.2.1.1 e he
    have W' : SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A :: Γ) := .cons W hAA'.hasType.1 hwe.2.1
    have hAdm' : Adm Δ (A :: Γ) (σ.cons e.tm) (ρ.push e.inp.T) :=
      .cons hAdm W' W.wf hA ⟨hNV e he, ihAd.codeAt hAdm hA⟩
    have hΓA' : ⊢ (A' :: Γ) := ⟨W.wf, _, hAA'.hasType.2⟩
    exact ((ihb hAdm').1 (hbody e he)).ctx hΓA' (.defeqHead W.wf hAA') Lookup.cons_head
  exact hle.trans hΔ (TShape.LE.T.2 ⟨.refl hwf.2.2.1, hwf.1, hwf.2.1, hAσ, hwf.2.2.2⟩)

/-- The `SoundEq` half of `lamDF`, both directions on the mirrored data —
which is why the rule carries its body premise twice, once over each
domain. -/
theorem sound_lam_eq {Γ : List VExpr} {A A' b b' : VExpr} {u : VLevel}
    (hAA' : Γ ⊢ A ≡ A' : .sort u)
    (ihA : SoundEq Γ A A') (ihAd : SoundTy Γ A (.sort u))
    (ihb : SoundEq (A :: Γ) b b') (ihb' : SoundEq (A' :: Γ) b b') :
    SoundEq Γ (.lam A b) (.lam A' b') := by
  intro Δ σ ρ hAdm m
  exact ⟨sound_lam_eq_of hAA' ihA ihAd ihb hAdm,
    sound_lam_eq_of hAA'.symm ihA.symm (ihAd.of_eq hAA' ihA) ihb'.symm hAdm⟩

/-! ## Application

Directedness at `app` is where the λ-shape's domain label pays for itself.
Two `app` derivations for the same term look their
arguments up in two λ-shapes of `F`, at those shapes' own labels `A₁`,
`A₂`.  A common upper bound of the two λ-shapes is a λ-shape, its graph
covers both, and
the order on λ-shapes makes its label definitionally equal to both — so
the two lookups become lookups in *one* graph at *one* query, whose
outputs the graph's coherence makes joinable.  No typing of `F` or of the
argument is used, which is what lets `SoundDir` stay over `Valuation.WF`
and be proved before soundness. -/

/-- `sound_beta_lookup` for a Π's codomain graph: every lookup in it at a
label of the domain's type is an approximant of the codomain at that
label, each entry moved there by `VEnv.IsDefEq.stage` along its own label
equation and the joins by the codomain's directedness. -/
theorem sound_graph_lookup {Γ Δ : List VExpr} {A B : VExpr} {σ ρ} {u : VLevel}
    (hΓA : ⊢ (A :: Γ)) (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v)
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {n} {g : ShapeFun n}
    (hbody : ∀ e ∈ g, Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    {ty tm : VExpr} {x : TShape} (hx : TShape.WF Δ x) (hwρ : Valuation.WF Δ Γ ρ)
    (hq : Δ ⊢ tm : ty) (hty : TyEq Δ ty (A.subst σ)) {c : TShape}
    (hc : TEvaluates Δ g ty tm x c) :
    Interp Δ (A :: Γ) B (σ.cons tm) (ρ.push x) c := by
  have hdir := (VEnv.IsDefEq.dir hΓA hB).1
  have Wtm : SubstEq Δ (σ.cons tm) (σ.cons tm) (A :: Γ) := .cons W hA (hty.defeqDF hq)
  induction hc with
  | bot => exact .bot
  | @entry ej hej hlabj hin =>
    obtain ⟨_, htmj⟩ := hlabj
    have Wcons : SubstEq Δ (σ.cons ej.tm) (σ.cons tm) (A :: Γ) :=
      .cons W hA (hty.defeqDF htmj)
    exact Interp.mono_val hΔ (Valuation.LE.push.2 ⟨Valuation.LE.refl hwρ, hin⟩)
      (VEnv.IsDefEq.stage hΓA hB hΔ Wcons (hbody ej hej))
  | lower hle' _ ih => exact ih.mono hΔ hle'
  | join _ _ _ ih₁ ih₂ => exact (hdir.join hΔ Wtm (hwρ.push hx) ih₁ ih₂).2

/-- Directedness of an instantiation, from the two terms' own.

`Interp.inst` reads an approximant of `b[a]` as an approximant of `b` at a
slot approximating `a`, so two of them go to one slot by `a`'s
directedness and then to one shape by `b`'s.  Needed at `beta`: the
lookup's `join` rule lands on two approximants of `b[a]`. -/
theorem dir_inst {Γ Δ : List VExpr} {A a b B : VExpr} {u : VLevel} {σ ρ}
    (hA : Γ ⊢ A : .sort u) (ha : Γ ⊢ a : A) (hb : A :: Γ ⊢ b : B)
    (hPb : b.Pinned (A :: Γ)) (hAdm : Adm Δ Γ σ ρ) (hΓ : ⊢ Γ) (hadom : SoundTy Γ a A)
    -- `SoundDir` is out of reach here: `Interp.inst` needs `Subst.Saturates`,
    -- which needs `Adm` at the stage, and `SoundDir` offers only
    -- `Valuation.WF` at an arbitrary one.  So this is `SoundDir`'s body at
    -- the one stage we have.
    ⦃m₁ m₂⦄ (h₁ : Interp Δ Γ (b.inst a) σ ρ m₁) (h₂ : Interp Δ Γ (b.inst a) σ ρ m₂) :
    ∃ s, s.WF Δ ∧ Interp Δ Γ (b.inst a) σ ρ s ∧ m₁.LE Δ s ∧ m₂.LE Δ s := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have iha := (ha.dir hΓ).1
  have ihb := (hb.dir (show ⊢ (A :: Γ) from ⟨hΓ, _, hA⟩)).1
  have hwρ : ρ.WF Δ Γ := hAdm.wf
  have hinst {m : TShape} : Interp Δ Γ (b.inst a) σ ρ m ↔
      ∃ x, Interp Δ (A :: Γ) b ((Subst.one a).comp σ) (ρ.push x) m ∧ Interp Δ Γ a σ ρ x :=
    Interp.inst hΔ W.wf hA ha hb hPb W hAdm hadom hwρ
  obtain ⟨x₁, hb₁, hx₁⟩ := hinst.1 h₁
  obtain ⟨x₂, hb₂, hx₂⟩ := hinst.1 h₂
  obtain ⟨x, hwx, hx, hxle₁, hxle₂⟩ := iha hΔ W hwρ hx₁ hx₂
  have W' : SubstEq Δ ((Subst.one a).comp σ) ((Subst.one a).comp σ) (A :: Γ) := by
    rw [Subst.one_comp]; exact .cons W hA (ha.Lsubst hΔ W)
  have hb₁' := hb₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hxle₁⟩)
  have hb₂' := hb₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hxle₂⟩)
  obtain ⟨s, hws, hs, hs₁, hs₂⟩ := ihb hΔ W' (hwρ.push hwx) hb₁' hb₂'
  exact ⟨s, hws, hinst.2 ⟨x, hs, hx⟩, hs₁, hs₂⟩

/-! ## The type of an application

An approximant of `app f a` is below a lookup in the function's λ-shape at
the argument's label; `HasType.lam` covers that graph by its generator
`g₀`, whose entries' codes are lookups in the Π-shape's graph; and that
graph is covered by the canonical Π-shape's, whose outputs are the
codomain's interpretations.  So each code is a lookup in the canonical
graph at the canonical query, which `sound_graph_lookup` turns into an
approximant of `B` at the stage extended by `a[σ]`, and `Interp.inst`
into one of `B[a]`.

The slot works out: the generator sits *below* the λ-entry's input —
coverage is a lookup at the entry's own input — and that input is below
the argument's shape, so the slot the code is read at approximates `a`.

The `join` rule of the lookup lands on two typed shapes, and typing their
join is join-closure of a type's extension, which every consumer of a
relational lookup faces.  Each such point reaches the
subject join `TShape.Named.join` directly. -/

/-! ## The `app` label

`Interp.app` looks the argument up at the λ-shape's own domain label, so
the query type is pinned at every well-formed valuation: every entry's type
is that label, by `Shape.WF`.  What typing adds, at an admissible stage, is
that the label is the *syntactic* domain `A[σ]` of the function's Π-type:
`HasType.lam` requires the label to agree with the Π-shape's domain, and
the Π-shape approximating `Π A B` is labelled by `A[σ]`.  This is the η
condition: a slot of type `Π A B` holds only λ-shapes
labelled by (something definitionally equal to) `A[σ]`, as `λ A (f↑ 0)`
is. -/
theorem Interp.lam_label_ty {Γ Δ : List VExpr} {f A B : VExpr} {σ ρ}
    (hAdm : Adm Δ Γ σ ρ)
    (hty : SoundTy Γ f (.forallE A B))
    {n} {A' : VExpr} {g : ShapeFun n}
    (hf : Interp Δ Γ f σ ρ (Shape.T (n := n+1) (ShapeS.lam A' g))) :
    TyEq Δ A' (A.subst σ) := by
  have hΔ := hAdm.ctx
  obtain ⟨s, hs, hsty⟩ := hty.approx hAdm hf
  cases hsty with | lam _ _ _ hwPi _ _ _ _ hdom
  cases hs with | forallE _ _ hwf _ _ hle
  obtain ⟨hPi, _, _⟩ := hle.forallE_decomp hΔ hwf (.refl hwf.2.2.2.1)
  exact hdom.trans hPi.1

/-- `VExpr.Pinned`'s `app` condition, from the function's own typing: the
λ-shape's label is the Π's domain, and the argument is typed there. -/
theorem PinApp.of_sound {Γ : List VExpr} {A B f a : VExpr}
    (hf : SoundTy Γ f (.forallE A B)) (ha : Γ ⊢ a : A) : PinApp Γ f a := by
  intro Δ σ ρ n A' g hAdm hF
  exact .of_typed ha (hF.lam_label_ty hAdm hf)

/-- **Saturation at an application.**  The function's own saturation
gives a λ-approximant whose entries' *outputs* are hereditarily typed at
the codomain read there — `Named`'s second Π condition, and the reason it
is there — so the lookup's value is below one that is, the `lower` rule
being why this is up to the order and the `join` rule why the codes have
to join (`TShape.Named.join`, `dir_inst`). -/
theorem sound_app_dom {Γ : List VExpr} {A B f a : VExpr} {u v : VLevel}
    (hPB : B.Pinned (A :: Γ))
    (hΓ : ⊢ Γ) (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) (ha : Γ ⊢ a : A)
    (hadom : SoundTy Γ a A) (hft : Γ ⊢ f : .forallE A B) (hfty : SoundTy Γ f (.forallE A B))
    (hBaty : SoundTy Γ (B.inst a) (.sort v)) :
    SoundTy Γ (.app f a) (B.inst a) := by
  have hadir := (ha.dir hΓ).1
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hA⟩
  have hBdir := (hB.dir hΓA).1
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  have hAσ : Δ ⊢ A.subst σ : .sort u := hA.Lsubst hΔ W
  have haσ : Δ ⊢ a.subst σ : A.subst σ := ha.Lsubst hΔ W
  cases hm with
  | bot =>
    exact ⟨.bot, .bot, .bot, TShape.bot_le' rfl, .bot, .bot (.bot (.bot (.sort rfl))), .bot⟩
  | @app _ _ _ _ _ _ n g x y A₁ hF hx hev hle hst
  -- saturate the function
  obtain ⟨F', P, hF', hFle, hP, hNV, hPc⟩ := hfty hAdm hF
  -- its code is a Π-shape: `F'` dominates a λ-shape, so neither is `⊥`
  have hPpi : P.IsPi := by
    rcases (show P.2 = .bot ∨ P.IsPi from by
        cases hP with
        | bot => exact .inl rfl
        | forallE _ _ _ _ _ hlep => exact TShape.isPi_or_bot_of_le hlep trivial)
      with hb | h
    · cases TShape.le_bot hΔ (hNV.hasType.bot_r hΔ hb) hFle
    · exact h
  cases hNV with
  | base hnb => cases hnb hPpi.isBinder
  | ind => cases hPpi
  | @pi _ nP A' B' dP fP _ cs hty hent hin hevc hout
  -- the saturated function is a λ-shape, and the code's codomain
  -- graph is covered by the canonical one
  cases hty with
  | bot => cases TShape.le_bot hΔ rfl hFle
  | @lam nF _ _ A'' G _ _ _ _ G₀ hd hfo hwG hwPi hwG₀ hgG hG₀ev hG₀ty hlabG
  cases hP with | @forallE _ _ _ _ nc gc dc _ _ hAint hdty hwfc _ hbodyc hlePi
  obtain ⟨hPiLab, _, hcovc⟩ :=
    hlePi.forallE_decomp hΔ hwfc (.refl hwfc.2.2.2.1)
  -- the λ-shape's label is the domain
  have hA₁ : TyEq Δ A₁ (A.subst σ) := hF.lam_label_ty hAdm hfty
  -- a lookup in the code's codomain graph, at the canonical query,
  -- is an approximant of `B[a]`
  have toI {c : TShape} (hc : TEvaluates Δ fP (A.subst σ) (a.subst σ) x c) :
      Interp Δ Γ (B.inst a) σ ρ c := by
    refine (Interp.inst (A := A) (b := B) hΔ hΓ hA ha hB hPB W hAdm hadom hwρ).2 ⟨x, ?_, hx⟩
    rw [Subst.one_comp]
    refine sound_graph_lookup hΓA hA hB hΔ W hbodyc hx.wf hwρ haσ (TyEq.refl hAσ) ?_
    exact hc.trans hΔ fun e he => (hcovc e he).retype hPiLab.1
  -- the λ-shape's own lookup is covered by the saturated one
  have hcovG : ∀ e ∈ g, TEvaluates Δ G A₁ e.tm e.inp.T e.out.T :=
    hFle.lam_decomp hΔ hwG (.refl hwG.2.2.1)
  have hevG : TEvaluates Δ G A₁ (a.subst σ) x y := hev.trans hΔ hcovG
  -- every value of that lookup is below one that is hereditarily
  -- typed, and still a value of it
  have hwout : ∀ e ∈ G, e.out.T.WF Δ := fun e he =>
    TShape.WF.T.2 (hwG.2.2.1.1 e he).2.2.2
  -- the code's labels are the type's, by the order
  have hfσ : Δ ⊢ f.subst σ : (VExpr.forallE A B).subst σ := hft.Lsubst hΔ W
  obtain ⟨_, hA'ty⟩ := hwPi.1
  obtain ⟨_, hB'ty⟩ := hwPi.2.1
  have key {w : TShape} (hw' : TEvaluates Δ G A₁ (a.subst σ) x w) :
      ∃ w' c, TEvaluates Δ G A₁ (a.subst σ) x w' ∧ w.LE Δ w' ∧
        Interp Δ Γ (B.inst a) σ ρ c ∧ c.Named Δ w' ((VExpr.app f a).subst σ) := by
    induction hw' with
    | bot =>
      exact ⟨.bot, .bot, .bot, .refl trivial, .bot, .bot (.bot (.bot (.sort rfl)))⟩
    | @entry q hq hlabq hinq =>
      -- the entry's output is `Named` at its code, which is an
      -- approximant of `B[a]` once moved to the canonical query
      obtain ⟨pc, hpc, hpceq⟩ : ∃ pc ∈ cs, pc.1 = ⟨q.tm, q.inp.T, q.out.T⟩ := by
        have : (⟨q.tm, q.inp.T, q.out.T⟩ : Entry TShape) ∈
            (Shape.T (n := nF+1) (ShapeS.lam A'' G)).entries :=
          List.mem_map_of_mem (f := fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) hq
        rw [hent, List.mem_map] at this
        obtain ⟨pc, hpc, heq⟩ := this
        exact ⟨pc, hpc, heq⟩
      have hcode := hevc pc hpc
      have hdomq := hout pc hpc
      rw [hpceq] at hcode hdomq
      have hqA' : TyEq Δ A₁ A' := hA₁.trans hPiLab.1.symm
      refine ⟨q.out.T, pc.2, .entry q hq hlabq hinq, ?_, ?_, ?_⟩
      · exact .refl (TShape.WF.T.2 (hwG.2.2.1.1 q hq).2.2.2)
      · refine toI (hcode.mono hΔ ?_ hinq)
        exact ⟨hPiLab.1, hqA'.defeqDF hlabq.2⟩
      · -- the entry's output names `app f q.tm`, which the label
        -- equation moves to `app f a`, through the entry's own code
        have hwq := hwG.2.2.1.1 q hq
        have hqtm : Δ ⊢ q.tm : A' := hlabG.defeqDF hwq.2.1
        have hcc : pc.2.WF Δ (B'.inst q.tm) :=
          .lookup hΔ hwPi.2.2.2.1 hwPi.2.2.2.1.canon hA'ty hB'ty hcode
        have hcc' : pc.2.WF Δ ((B.subst σ.lift).inst q.tm) :=
          hcc.conv (hPiLab.2.inst' hΔ hA'ty (hqtm.symm.trans hqtm)).symm
        have hqa : Δ ⊢ q.tm ≡ a.subst σ : A.subst σ := hA₁.defeqDF hlabq.2
        have happ := VEnv.IsDefEq.appDF hfσ hqa
        exact hdomq.defeq hΔ hcc' happ
    | lower hle' _ ih =>
      obtain ⟨w', c, hw'', hlew, hIc, hdc⟩ := ih
      exact ⟨w', c, hw'', hle'.trans hΔ hlew, hIc, hdc⟩
    | @join w₁ w₂ hcj hv₁ hv₂ ih₁ ih₂
    obtain ⟨w₁', c₁, hv₁', hle₁, hI₁, hd₁⟩ := ih₁
    obtain ⟨w₂', c₂, hv₂', hle₂, hI₂, hd₂⟩ := ih₂
    -- the two values join, being lookups in one coherent graph
    have hcw : w₁'.Compat Δ w₂' := by
      refine TEvaluates.compat hΔ ?_ hx.wf hv₁' hv₂'
      exact hwG.2.2.1.2.retype (TyEq.symm (TShape.LE.lam_dom hFle))
    -- and so do their codes, inside `B[a]`'s extension
    obtain ⟨c, hwc, hIc, hlc₁, hlc₂⟩ := dir_inst (b := B) hA ha hB hPB hAdm hΓ hadom hI₁ hI₂
    have hcty := hBaty.isType hAdm hIc
    have hj := TShape.le_join hΔ (hv₁'.wf hΔ hwout) (hv₂'.wf hΔ hwout) hcw
    refine ⟨w₁'.join w₂', c, .join hcw hv₁' hv₂', ?_, hIc, ?_⟩
    · exact TShape.join_le hΔ (hle₁.trans hΔ hj.1) (hle₂.trans hΔ hj.2)
    exact (hd₁.mono_r hΔ hlc₁ hcty).join hΔ hcw (hd₂.mono_r hΔ hlc₂ hcty)
  obtain ⟨y', c, hy', hyle, hIc, hdc⟩ := key hevG
  -- the saturated function's own label, which the clause reads at
  have hA'' : TyEq Δ A₁ A'' := hA₁.trans (hF'.lam_label_ty hAdm hfty).symm
  have hwy' := hy'.wf hΔ hwout
  refine ⟨y', c, ?_, hle.trans hΔ hyle, hIc, hdc, hBaty.codeAt hAdm hIc⟩
  exact .app hF' hx (hy'.label ⟨hA'', hA₁.symm.defeqDF haσ⟩) (.refl hwy') (hst.retype hA'')

/-- The `SoundEq` half of `appDF`: the same shape is read out of the same
graph, at a query whose term has moved along `a ≡ a'`.  The query's *type*
is the λ-shape's label, so the equation has to be transported there, and
`Interp.lam_label_ty` is what says the label is `A[σ]`. -/
theorem sound_app_eq_of {Γ : List VExpr} {A B f f' a a' : VExpr}
    (haa' : Γ ⊢ a ≡ a' : A) (hfty : SoundTy Γ f (.forallE A B))
    (ihf : SoundEq Γ f f') (iha : SoundEq Γ a a')
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m : TShape} (H : Interp Δ Γ (.app f a) σ ρ m) :
    Interp Δ Γ (.app f' a') σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  cases H with | bot => exact .bot | app hF hx hev hle hty
  have hA₁ := hF.lam_label_ty hAdm hfty
  refine .app ((ihf hAdm).1 hF) ((iha hAdm).1 hx) ?_ hle (.of_typed haa'.hasType.2 hA₁)
  exact hev.mono hΔ ⟨hA₁.refl_l, hA₁.symm.defeqDF (haa'.Lsubst hΔ W)⟩ (.refl hx.wf)

/-- The `SoundEq` half of `appDF`. -/
theorem sound_app_eq {Γ : List VExpr} {A B f f' a a' : VExpr}
    (hff' : Γ ⊢ f ≡ f' : .forallE A B) (haa' : Γ ⊢ a ≡ a' : A)
    (hfty : SoundTy Γ f (.forallE A B))
    (ihf : SoundEq Γ f f') (iha : SoundEq Γ a a') :
    SoundEq Γ (.app f a) (.app f' a') := by
  intro Δ σ ρ hAdm m
  exact ⟨sound_app_eq_of haa' hfty ihf iha hAdm,
    sound_app_eq_of haa'.symm (hfty.of_eq hff' ihf) ihf.symm iha.symm hAdm⟩

/-! ## β

The rule is padded with typings of both sides, so only `SoundEq` has
content (intgrah's `of_typings` observation).

`→` is the graph lookup unfolded: the function's λ-shape is covered by the
rule's own graph, each of whose entries carries the body at the entry's
label and input, and the entry's label is definitionally the argument, so
`VEnv.IsDefEq.stage` puts the body at the argument's stage and `Interp.inst`
reads it as an approximant of `e[e']`.  The lookup's `join` rule lands on
two of those, which is why `dir_inst` is needed.

`←` builds the one-entry λ-shape `[(A[σ], e'[σ], x, m)]` and looks `m` up
in it.  The input is typed because `SoundTy e' A` types *every*
approximant of `e'`, so nothing has to be enlarged. -/

theorem sound_beta_lookup {Γ Δ : List VExpr} {A B e e' : VExpr} {σ ρ} {u : VLevel}
    (hΓA : ⊢ (A :: Γ)) (hA : Γ ⊢ A : .sort u) (hbe : A :: Γ ⊢ e : B)
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {n} {g : ShapeFun n} (hwf : Shape.WF (n := n+1) Δ (.lam (A.subst σ) g))
    (hbody : ∀ e₀ ∈ g, Interp Δ (A :: Γ) e (σ.cons e₀.tm) (ρ.push e₀.inp.T) e₀.out.T)
    {x : TShape} (hx : Interp Δ Γ e' σ ρ x)
    (hdir : ∀ {{m₁ m₂}}, Interp Δ Γ (e.inst e') σ ρ m₁ → Interp Δ Γ (e.inst e') σ ρ m₂ →
      ∃ s, s.WF Δ ∧ Interp Δ Γ (e.inst e') σ ρ s ∧
        m₁.LE Δ s ∧ m₂.LE Δ s)
    (hinst : ∀ {m : TShape}, Interp Δ Γ (e.inst e') σ ρ m ↔
      ∃ x, Interp Δ (A :: Γ) e ((Subst.one e').comp σ) (ρ.push x) m ∧ Interp Δ Γ e' σ ρ x)
    {c : TShape} (hc : TEvaluates Δ g (A.subst σ) (e'.subst σ) x c) :
    Interp Δ Γ (e.inst e') σ ρ c := by
  induction hc with
  | bot => exact .bot
  | @entry ej hej hlab hin =>
    have hwe := hwf.2.2.1.1 ej hej
    obtain ⟨hty, htm⟩ := hlab
    have Wcons : SubstEq Δ (σ.cons ej.tm) (σ.cons (e'.subst σ)) (A :: Γ) :=
      .cons W hA (hty.defeqDF htm)
    refine hinst.2 ⟨ej.inp.T, ?_, hx.mono hΔ hin⟩
    rw [Subst.one_comp]
    exact hbe.stage hΓA hΔ Wcons (hbody ej hej)
  | lower hle' _ ih => exact ih.mono hΔ hle'
  | join _ _ _ ih₁ ih₂
  obtain ⟨s, hws, hs, hle₁, hle₂⟩ := hdir ih₁ ih₂
  exact hs.mono hΔ (TShape.join_le hΔ hle₁ hle₂)

theorem sound_beta {Γ : List VExpr} {A B e e' : VExpr} {u : VLevel}
    (hPe : e.Pinned (A :: Γ))
    (hΓ : ⊢ Γ) (hA : Γ ⊢ A : .sort u) (hbe : A :: Γ ⊢ e : B) (he' : Γ ⊢ e' : A)
    (ihA : SoundTy Γ A (.sort u)) (ihe'dom : SoundTy Γ e' A) :
    SoundEq Γ (.app (.lam A e) e') (e.inst e') := by
  have ihe'dir := (he'.dir hΓ).1
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hA⟩
  have ihedir := (hbe.dir hΓA).1
  intro Δ σ ρ hAdm m
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ Γ := hAdm.wf
  have hAσ : Δ ⊢ A.subst σ : .sort u := hA.Lsubst hΔ W
  have he'σ : Δ ⊢ e'.subst σ : A.subst σ := he'.Lsubst hΔ W
  have hinst {m : TShape} : Interp Δ Γ (e.inst e') σ ρ m ↔
      ∃ x, Interp Δ (A :: Γ) e ((Subst.one e').comp σ) (ρ.push x) m ∧ Interp Δ Γ e' σ ρ x :=
    Interp.inst hΔ hΓ hA he' hbe hPe W hAdm ihe'dom hwρ
  have hdir := dir_inst (b := e) hA he' hbe hPe hAdm hΓ ihe'dom
  constructor
  · intro h
    cases h with | bot => exact .bot | app hF hx hev hle
    cases hF with | lam hAint hd hwf _ hbody hlelam
    -- the function's λ-shape is covered by the rule's own graph, and
    -- the order makes its label the domain, so the lookup moves there
    have hev' := (hev.trans hΔ (hlelam.lam_decomp hΔ hwf (.refl hwf.2.2.1))).retype hlelam.lam_dom
    exact (sound_beta_lookup hΓA hA hbe hΔ W hwf hbody hx hdir hinst hev').mono hΔ hle
  intro h
  obtain ⟨n, s⟩ := m
  by_cases hb : s.IsBot
  · rw [Shape.WF.eq_bot_of_isBot (s := s) h.wf hb]; exact .bot
  obtain ⟨x₀, hbody₀, hx₀⟩ := hinst.1 h
  -- the argument's approximant, enlarged until hereditarily typed:
  -- that is what the λ-clause's slot asks of it
  obtain ⟨x, d, hx, hlex, hd, hNV, _⟩ := ihe'dom hAdm hx₀
  have hbody : Interp Δ (A :: Γ) e ((Subst.one e').comp σ) (ρ.push x) ⟨n, s⟩ :=
    hbody₀.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hlex⟩)
  -- one entry, at a level above both the argument's shape and the value
  obtain ⟨k, hkx, hkn⟩ : ∃ k, x.1 ≤ k ∧ n ≤ k :=
    ⟨max x.1 n, Nat.le_max_left .., Nat.le_max_right ..⟩
  have hwx : (x.2.lift k).WF Δ := (Shape.lift_wf hkx).2 hx.wf
  have hws : (s.lift k).WF Δ := (Shape.lift_wf hkn).2 h.wf
  have hnb : ¬ (s.lift k).IsBot := fun hbb => hb ((Shape.lift_isBot hkn).1 hbb)
  have hwg : Shape.WF (n := k+1) Δ (.lam (A.subst σ) [⟨e'.subst σ, x.2.lift k, s.lift k⟩]) := by
    refine ⟨by simp, ?_, ⟨?_, ?_⟩, .refl hAσ⟩
    · intro e₀ he₀; cases he₀ with | head => exact hnb | tail _ h => cases h
    · intro e₀ he₀
      cases he₀ with | head => exact ⟨(.step hAσ), he'σ, hwx, hws⟩ | tail _ h => cases h
    · intro e₀ he₀ e₁ he₁ Θ τ hΘ Wτ _ _
      cases he₀ with | tail _ h => cases h | head
      cases he₁ with | tail _ h => cases h | head
      exact (hws.subst hΘ Wτ).coherent
  have hlam : Interp Δ Γ (.lam A e) σ ρ
      (Shape.T (n := k+1) (.lam (A.subst σ) [⟨e'.subst σ, x.2.lift k, s.lift k⟩])) := by
    refine .lam hd (ihA.isType hAdm hd) hwg ?_ ?_ (.refl hwg) ⟨u, hA⟩
    · intro e₀ he₀
      cases he₀ with | head => exact hNV.lift_subject hΔ hkx | tail _ h => cases h
    · intro e₀ he₀
      cases he₀ with | tail _ h => cases h | head
      refine Interp.lift (m := ⟨n, s⟩) hΔ hkn ?_
      refine Interp.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, .le_lift hΔ hkx hx.wf⟩) ?_
      rw [← Subst.one_comp]; exact hbody
  refine .app hlam (hx.lift hΔ hkx) ?_ (.le_lift (m := ⟨n, s⟩) hΔ hkn h.wf) ?_
  · exact .entry ⟨e'.subst σ, x.2.lift k, s.lift k⟩ (.head _) (.refl hAσ he'σ) (.refl hwx)
  exact .of_typed he' (.refl hAσ)

/-! ## Inversion at the level of `SoundEq`

The labels are in the shapes, so a semantic equality of two types yields
the *syntactic* equalities of their labels: probe with the type's own
label-only approximant, move it across with the equality at the identity
stage and the `⊥` valuation (admissible for free, `Adm.bot`), and read the
label back off the order.

These are stated over `SoundEq` rather than over `Γ ⊢ · ≡ · : _` because
that is the form the `eq` conclusion hands over inside the induction.
`Inversion.lean` derives the syntactic corollaries by feeding them
`IsDefEq.sound`. -/

theorem SoundEq.sort_inv {Γ : List VExpr} {u v : VLevel}
    (hΓ : ⊢ Γ) (H : SoundEq Γ (.sort u) (.sort v)) : u ≈ v := by
  have h := (H (.bot hΓ (.id hΓ))).1 .sort'
  have hle := h.le_sort
  exact Univ.exact ((TShape.LE.def_mp (k := 0) (Nat.le_refl 0) (Nat.le_refl 0)) hle)

theorem SoundEq.forallE_inv {Γ : List VExpr} {A₀ B₀ A₁ B₁ : VExpr} {u v : VLevel}
    (hΓ : ⊢ Γ) (hA₀ : Γ ⊢ A₀ : .sort u) (hB₀ : A₀ :: Γ ⊢ B₀ : .sort v)
    (H : SoundEq Γ (.forallE A₀ B₀) (.forallE A₁ B₁)) :
    PiLabelEq Γ A₀ B₀ A₁ B₁ := by
  -- the probe: the Π's own label, with nothing else in it
  have hprobe : Interp Γ Γ (.forallE A₀ B₀) .id .nil
      (Shape.T (n := 1) (.piAtom (A₀.subst .id) (B₀.subst Subst.id.lift))) := by
    refine Interp.piAtom (u := u) (v := v) ?_ ?_ hA₀ hB₀
    · simpa using hA₀
    · simpa using hB₀
  -- the equality moves it across, at the identity stage and the `⊥` valuation
  have hmove := (H (.bot hΓ (.id hΓ))).1 hprobe
  simp only [subst_id, VExpr.id_lift] at hmove
  -- and the label reads back off it
  have hlab := hmove.le_piAtom
  simp only [subst_id, VExpr.id_lift] at hlab
  exact hlab

/-! ## The target

The one theorem this development is for.  `popl27` needs `LogRel.lean` and
`Adequacy.lean` on top of its soundness theorem to get inversion; here the
labels carry the syntax through the model, so the inversion principles
(`Inversion.lean`) are corollaries of this statement alone. -/

/-! ## The soundness theorem

Four fields and three notions: the terms have the same approximants
(`SoundEq`, his `HasEquality`), every approximant of the left one is
below a typed one (`SoundTy`, his `HasFixedness`), and both sides are
`Pinned`.  Directedness is `VEnv.IsDefEq.dir` above; his
`HasSubstitution`/`HasRenaming` are `Interp.to_substTerm`/`Interp.weak'`;
his `PiReady` dissolves into
`VEnv.IsDefEq.dir` of the domain and the codomain; his `regular` is never
used, here or there. -/

/-- What one derivation yields, as a record so that projections are
named. -/
structure Sound (Γ : List VExpr) (t t' A : VExpr) : Prop where
  /-- The two sides have the same approximants. -/
  eq : SoundEq Γ t t'
  /-- Semantic typing: every approximant is below a hereditarily typed
  one.  The right-hand side needs no field of its own: `SoundTy.of_eq`
  moves this one across `eq`. -/
  ty : SoundTy Γ t A
  /-- The clause conditions `Interp.to_substTerm` reads. -/
  pin : t.Pinned Γ
  /-- And for the right-hand side, which `symm` needs. -/
  pin' : t'.Pinned Γ

/-- Attach the two `Pinned` conclusions to a lemma that proves the other
two, so the atoms and the purely structural rules stay one-liners. -/
theorem and_pinned {Γ : List VExpr} {t t' A : VExpr}
    (h : SoundEq Γ t t' ∧ TypedAt Γ t A) (hp : t.Pinned Γ) (hp' : t'.Pinned Γ)
    (hd : SoundTy Γ t A) : Sound Γ t t' A :=
  ⟨h.1, hd, hp, hp'⟩

/-- The same, when the type only *filters* -- its approximants are never
binders, so the typing is already hereditary and saturation is free.
This is every atom and every type former. -/
theorem and_pinned_filter {Γ : List VExpr} {t t' A : VExpr} {u : VLevel}
    (h : SoundEq Γ t t' ∧ TypedAt Γ t A) (hp : t.Pinned Γ) (hp' : t'.Pinned Γ)
    (hnb : ∀ {Δ : List VExpr} {σ ρ : _} {a : TShape}, Interp Δ Γ A σ ρ a → ¬ a.IsBinder)
    (hct : CodeAt Γ t) (hcA : SoundTy Γ A (.sort u)) :
    Sound Γ t t' A :=
  ⟨h.1, .of_typedAt hnb h.2 hct hcA.codeAt, hp, hp'⟩

/-! ### The atoms' semantic typing, upfront

A sort is below one canonical shape, and its type names itself — so its
case of the induction below uses no induction hypothesis at all, and is a
theorem in its own right. -/

theorem soundTy_sort {Γ : List VExpr} {r : VLevel} (hr : r.WF LModel.U) :
    SoundTy Γ (.sort r) (.sort (.succ r)) :=
  .of_typedAt (fun ha => TShape.not_binder_of_le ha.le_sort id)
    (sound_atom Interp.le_sort .sort' (.sort rfl)).2 (.sort hr) (.sort hr)

/-! ## η

An approximant of `e` is one of its expansion, and that is where the
slot discipline pays: saturation (`SoundTy`) gives a λ-approximant above
it whose entry inputs are *hereditarily* typed, which is exactly what
`Interp.lam`'s slot asks, and the expansion's bodies are then that
approximant's own lookups (`TEvaluates.refl`).  The original gets the
same effect from its λ clause, which reads the body at the input
normalised at the domain. -/

theorem sound_eta_of {Γ : List VExpr} {A B e : VExpr} {u : VLevel} (hΓ : ⊢ Γ)
    (hA : Γ ⊢ A : .sort u) (ihedom : SoundTy Γ e (.forallE A B))
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m : TShape} (hm : Interp Δ Γ e σ ρ m) :
    Interp Δ Γ (.lam A (.app e.lift (.bvar 0))) σ ρ m := by
  have hΔ := hAdm.ctx
  obtain ⟨m', p, hm', hle, hp, hNV, _⟩ := ihedom hAdm hm
  have hmbot : m.2 = .bot → Interp Δ Γ (.lam A (.app e.lift (.bvar 0))) σ ρ m := by
    intro hb
    obtain ⟨k, s⟩ := m
    cases k with
    | zero => cases s with
      | bot => exact .bot
      | sort r => cases hb
    | succ k => cases s <;> first | exact .bot | exact absurd hb (by simp [Shape.bot])
  -- the code is an approximant of a Π, so it is `⊥` or a Π-shape
  have hpi : p.2 = .bot ∨ p.IsPi := by
    cases hp with
    | bot => exact .inl rfl
    | forallE _ _ _ _ _ hlep => exact TShape.isPi_or_bot_of_le hlep trivial
  cases hNV with
  | base hnb hty =>
    -- not a Π-shape, so `⊥` — and then so is the subject
    have hb : p.2 = .bot := hpi.resolve_right (fun h => hnb h.isBinder)
    exact hmbot (TShape.le_bot hΔ (hty.bot_r hΔ hb) hle)
  | ind hty =>
    rcases hpi with hb | h
    · exact hmbot (TShape.le_bot hΔ (hty.bot_r hΔ hb) hle)
    · cases h
  | @pi _ n A' B' d f _ cs hty hent hin hev hout
  -- the dominating approximant is a λ-shape, and its entries' inputs
  -- are hereditarily typed at the Π's domain
  cases hty with
  | bot hb => exact hmbot (TShape.le_bot hΔ rfl hle)
  | @lam nm n₀ _ A₀ g _ _ _ _ g₀ hd hfo hwg hwPi hwg₀ hg hg₀ev hg₀ty hlab
  -- the Π-code's own label and domain, read off `hp`
  cases hp with | @forallE _ _ _ _ k g₁ d₁ _ _ hAint hdty₁ hwf₁ _ hbody₁ hle₁
  obtain ⟨hPiLab, hdle, _⟩ := hle₁.forallE_decomp hΔ hwf₁ (.refl hwf₁.2.2.2.1)
  have hAσ : TyEq Δ A₀ (A.subst σ) := hlab.trans hPiLab.1
  have hdA : Interp Δ Γ A σ ρ d.T := hAint.mono hΔ hdle
  -- the λ-shape, relabelled at the syntactic domain
  have hwg' : (Shape.lam (A.subst σ) g).WF Δ :=
    ⟨hwg.1, hwg.2.1, hwg.2.2.1.retype hAσ, hAσ.refl_r⟩
  refine .lam hdA hd hwg' (fun q hq => ?_) (fun q hq => ?_) ?_ ⟨u, hA⟩
  · -- the inputs: saturation put them there
    obtain ⟨pc, hpc, hpceq⟩ : ∃ pc ∈ cs, pc.1 = ⟨q.tm, q.inp.T, q.out.T⟩ := by
      have : (⟨q.tm, q.inp.T, q.out.T⟩ : Entry TShape) ∈
          (Shape.T (n := nm+1) (ShapeS.lam A₀ g)).entries :=
        List.mem_map_of_mem (f := fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) hq
      rw [hent, List.mem_map] at this
      obtain ⟨pc, hpc, heq⟩ := this
      exact ⟨pc, hpc, heq⟩
    have := hin pc hpc
    rw [hpceq] at this
    exact this
  · -- the body: a lookup in the same λ-shape, at that entry
    have hwe := hwg.2.2.1.1 q hq
    have hm'' : Interp Δ Γ e ((σ.cons q.tm).lift_l Lift.refl.skip) ρ
        (Shape.T (n := nm+1) (ShapeS.lam A₀ g)) := hm'
    have hfun : Interp Δ (A :: Γ) e.lift (σ.cons q.tm) (ρ.push q.inp.T)
        (Shape.T (n := nm+1) (ShapeS.lam A₀ g)) := by
      rw [lift_eq_lift']
      exact Interp.weak' (Γ' := A :: Γ) (ρ' := ρ.push q.inp.T) hΓ hm'' (.skip .refl) (fun _ => rfl)
    have hstable : Stable Δ (A :: Γ) (σ.cons q.tm) (.bvar 0) A₀ := by
      refine .of_typed (.bvar .zero) ?_
      show TyEq Δ A₀ (A.lift.subst (σ.cons q.tm))
      rw [show A.lift.subst (σ.cons q.tm) = A.subst σ from lift_subst_cons]
      exact hAσ
    have hwi := TShape.WF.T.2 hwe.2.2.1
    refine .app hfun (.bvar .zero (.refl hwi)) ?_ (.refl (TShape.WF.T.2 hwe.2.2.2)) hstable
    exact .entry q hq ⟨hwg.2.2.2, hwe.2.1⟩ (.refl hwi)
  · -- and it dominates `m`, the labels being definitionally equal
    refine hle.trans hΔ ?_
    exact TShape.LE.T.2 ⟨.refl hwg.2.2.1, hwg.1, hwg.2.1, hAσ, hwg.2.2.2⟩

/-- **η**, the easy direction: an approximant of the expansion is one of
`e`.  Each entry's body is a lookup in a λ-approximant of `e` one binder
up, `Interp.unweak` brings it down, directedness puts one approximant
above them all, and the lookup-coverage order is what
lets the expansion's graph be covered by it — an entry's output is a
*join* of outputs, which entry-by-entry coverage could not reach. -/
theorem sound_eta_to {Γ : List VExpr} {A B e : VExpr} {u : VLevel} (hΓ : ⊢ Γ)
    (hA : Γ ⊢ A : .sort u) (he : Γ ⊢ e : .forallE A B)
    (ihety : SoundTy Γ e (.forallE A B))
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m : TShape} (hm : Interp Δ Γ (.lam A (.app e.lift (.bvar 0))) σ ρ m) :
    Interp Δ Γ e σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have ihedir := (he.dir hΓ).1
  have hwρ := hAdm.wf
  cases hm with
  | bot => exact .bot
  | @lam _ _ _ _ n g d _ _ hdA hdty hwf _ hbody hle hAt
  -- each entry's body is an application of `e` one binder up
  have hent (q) (hq : q ∈ g) : ∃ (k : Nat) (Aq : VExpr) (gq : ShapeFun k) (xq : TShape),
      Interp Δ Γ e σ ρ (Shape.T (n := k+1) (ShapeS.lam Aq gq)) ∧
      xq.LE Δ q.inp.T ∧ TEvaluates Δ gq Aq q.tm xq q.out.T := by
    have hb := hbody q hq
    generalize hqo : (q.out.T : TShape) = mo at hb
    cases hb with
    | bot =>
      -- a well-formed λ-shape has no `⊥` output
      refine (hwf.2.1 q hq ?_).elim
      obtain ⟨qtm, qinp, qout⟩ := q
      cases n <;> cases qout <;> first | trivial | cases hqo
    | @app _ _ _ _ _ _ k gq xq y Aq hF hx hev hley hst
    refine ⟨k, Aq, gq, xq, ?_, ?_, ?_⟩
    · -- the function, one binder down
      exact hF.unweak_slot hΔ hΓ (.skip .refl) he (.cons W hA (hwf.2.2.1.1 q hq).2.1)
    · exact Interp.le_bvar (i := 0) (ρ := ρ.push q.inp.T) hx
    · subst hqo
      exact .lower hley hev
  -- per entry, a λ-approximant of `e` whose lookup covers that entry
  have hent' (q) (hq : q ∈ g) : ∃ E : TShape, Interp Δ Γ e σ ρ E ∧ E.IsLam ∧
      ∀ {k : Nat} {A' : VExpr} {G : ShapeFun k},
        TShape.LE Δ E (Shape.T (n := k+1) (ShapeS.lam A' G)) →
        Shape.WF (n := k+1) Δ (ShapeS.lam A' G) →
        TEvaluates Δ G (A.subst σ) q.tm q.inp.T q.out.T := by
    obtain ⟨k, Aq, gq, xq, hEq, hxle, hev⟩ := hent q hq
    refine ⟨_, hEq, trivial, fun {k' A' G} hEle hwG => ?_⟩
    have hcov := hEle.lam_decomp hΔ hwG (.refl hwG.2.2.1)
    have h2 := (hev.trans hΔ hcov).mono_inp hΔ hxle
    refine h2.label ?_
    have hAq : TyEq Δ Aq (A.subst σ) := hEq.lam_label_ty hAdm ihety
    exact ⟨hAq, hAq.symm.defeqDF (hwf.2.2.1.1 q hq).2.1⟩
  -- one approximant of `e` above all of them
  obtain ⟨g₀, hmap, hall⟩ := List.exists_pairs hent'
  obtain ⟨E, hwE, hE, hleE⟩ :=
    Interp.list_ub hΓ he hΔ W hwρ (ms := Prod.snd) g₀ (fun p hp => (hall p hp).1)
  -- it is a λ-shape, dominating one
  obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ g := by
    cases g with
    | nil => cases hwf.1 rfl
    | cons q g' => exact ⟨q, .head _⟩
  obtain ⟨p₀, hp₀, hp₀eq⟩ : ∃ p ∈ g₀, p.1 = q₀ := by
    have : q₀ ∈ g₀.map Prod.fst := by rw [hmap]; exact hq₀
    obtain ⟨p, hp, heq⟩ := List.mem_map.1 this
    exact ⟨p, hp, heq⟩
  have hLam : E.IsLam := TShape.isLam_of_le (hleE p₀ hp₀) (hall p₀ hp₀).2.1
  -- so it is `lam A' G`, and every entry of `g` is a lookup in `G`
  obtain ⟨kE, sE⟩ := E
  cases kE with | zero => cases hLam | succ kE
  cases sE with | lam A' G => ?_ | _ => cases hLam
  have hwE' : Shape.WF (n := kE+1) Δ (ShapeS.lam A' G) := hwE
  have hcov (q) (hq : q ∈ g) : TEvaluates Δ G (A.subst σ) q.tm q.inp.T q.out.T := by
    obtain ⟨p, hp, hpeq⟩ : ∃ p ∈ g₀, p.1 = q := by
      have : q ∈ g₀.map Prod.fst := by rw [hmap]; exact hq
      obtain ⟨p, hp, heq⟩ := List.mem_map.1 this
      exact ⟨p, hp, heq⟩
    have := (hall p hp).2.2 (hleE p hp) hwE'
    rw [hpeq] at this
    exact this
  refine hE.mono hΔ (hle.trans hΔ ?_)
  -- the comparison, at a level above both graphs
  have hkn : n ≤ max n kE := Nat.le_max_left ..
  have hkE : kE ≤ max n kE := Nat.le_max_right ..
  have hlabE : TyEq Δ A' (A.subst σ) := hE.lam_label_ty hAdm ihety
  refine (TShape.LE.def hΔ (Nat.succ_le_succ hkn) (Nat.succ_le_succ hkE)).2 ?_
  refine ⟨⟨?_, (ShapeFun.lift_wf hkn).2 hwf.2.2.1, ?_⟩, ?_, ?_, hlabE.symm, hwf.2.2.2⟩
  · -- the coverage: each entry's output is a lookup in `G`
    intro e he
    obtain ⟨q, hq, rfl⟩ := ShapeFun.mem_lift.1 he
    have h1 := (hcov q hq).lift_graph hΔ hkE fun e he => (hwE'.2.2.1.1 e he).2.2
    have h2 : TEvaluates Δ (ShapeFun.lift (Shape.lift (max n kE)) G) (A.subst σ) q.tm
        (q.inp.lift (max n kE)).T q.out.T :=
      h1.mono_inp hΔ (TShape.LE.le_lift hΔ (m := q.inp.T) hkn (hwf.2.2.1.1 q hq).2.2.1)
    have hwG := ((ShapeFun.lift_wf hkE).2 hwE'.2.2.1).retype hlabE
    have hwq := (Shape.lift_wf hkn).2 (hwf.2.2.1.1 q hq).2.2.1
    obtain ⟨c', hc', hev'⟩ := h2.toEval hΔ hwG hwq
    refine .lower ?_ hev'
    have hlo := TShape.LE.lift_le hΔ (m := q.out.T) hkn (hwf.2.2.1.1 q hq).2.2.2
    exact TShape.LE.T.1 (hlo.trans hΔ hc')
  · exact ((ShapeFun.lift_wf hkE).2 hwE'.2.2.1).retype hlabE
  · refine fun h => hwf.1 ?_
    cases g with
    | nil => rfl
    | cons q g' => cases h
  · intro e he
    obtain ⟨q, hq, rfl⟩ := ShapeFun.mem_lift.1 he
    exact fun hb => hwf.2.1 q hq ((Shape.lift_isBot hkn).1 hb)

end Lean4Lean.Labelled
