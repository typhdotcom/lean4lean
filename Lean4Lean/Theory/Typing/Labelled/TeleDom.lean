import Lean4Lean.Theory.Typing.Labelled.RecIotaSound
import Lean4Lean.Theory.Typing.Labelled.TeleInputs

/-!
# Constructor shapes at arguments with semantic typings

A constructor applied to arguments with semantic typings at its telescope's instantiated entries
has its constructor shape, at inputs from `tele_inputs` (`ctorApp_tele`).
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## A constructor at arguments with inputs by position -/

/-- **`ctorApp_interp`, with each argument's input given with it**: a constructor applied to
arguments with typed inputs has the constructor shape at the arguments' labels, with fields above
the field inputs, among its approximants, when its instance is informative and the shape is not
degenerate: the constructor is not a structure's with η, or a field input is not `⊥`. -/
theorem ctorApp_interpN {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {es : List (VExpr × TShape)}
    (heta : ¬IsEtaCtor cn ∨ ∃ p ∈ es.drop d.params.length, p.2.2 ≠ .bot)
    (hargs : ArgsEq Γ (ctorArgTys d c ls) (es.map (·.1)) (es.map (·.1)))
    (hg : ∀ p ∈ es, Interp Δ Γ p.1 σ ρ p.2)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2) :
    ∃ K fv, Interp Δ Γ (.appN (.const cn ls) (es.map (·.1))) σ ρ
        (Shape.T (n := K+1) (.ctor cn ls (((es.map (·.1)).take d.params.length).map (·.subst σ))
          (((es.map (·.1)).drop d.params.length).map (·.subst σ)) fv)) ∧
      (∀ x ∈ fv, x.WF Δ) ∧
      List.Forall₂ (fun p x => p.2.LE Δ x.T) (es.drop d.params.length) fv ∧
      ∃ Dc, Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (Subst.dflt.consList ((es.map (·.1)).map (·.subst σ))) (Valuation.ofList (es.map (·.2))) Dc ∧
        Dc.HasType Δ .type ∧
        Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
          (Subst.dflt.consList ((es.map (·.1)).map (·.subst σ))))
          (.appN (.const cn ls) ((es.map (·.1)).map (·.subst σ)))
          (Shape.T (n := K+1) (.ctor cn ls (((es.map (·.1)).take d.params.length).map (·.subst σ))
            (((es.map (·.1)).drop d.params.length).map (·.subst σ)) fv)) ∧
      (T.ctors = [c] → ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ → ∀ {args₂ : List VExpr},
        ArgsEq Γ₂ (indArgTys d T ls) args₂ args₂ →
        (args₂.take d.params.length).map (·.subst σ₂) = (es.take d.params.length).map (·.1.subst σ) →
        (∀ r (_hr : r < d.params.length) (h₂ : r < args₂.length) (h : r < es.length),
          Interp Δ Γ₂ args₂[r] σ₂ ρ₂ es[r].2) →
        ∃ Dc', Interp Δ Γ₂ (.appN (.const T.name ls) args₂) σ₂ ρ₂ Dc' ∧ Dc'.HasType Δ .type ∧
          Dc'.Slot Δ ((VExpr.appN (.const T.name ls) args₂).subst σ₂)
            (.appN (.const cn ls) ((es.map (·.1)).map (·.subst σ)))
            (Shape.T (n := K+1) (.ctor cn ls (((es.map (·.1)).take d.params.length).map (·.subst σ))
              (((es.map (·.1)).drop d.params.length).map (·.subst σ)) fv))) := by
  have hTs : ⊢ (ctorArgTys d c ls).reverse := hc.tele' hls
  have hel : es.length = (ctorArgTys d c ls).length := by simpa using hargs.1
  have hgw : ∀ p ∈ es, p.2.WF Δ := fun p hp => (hg p hp).wf
  have hK : ∀ p ∈ es, p.2.1 ≤ (es.map fun p => p.2.1).foldr max 0 :=
    fun p hp => le_foldr_max (fun p : VExpr × TShape => p.2.1) hp
  generalize (es.map fun p => p.2.1).foldr max 0 = K at hK
  have hfvw : ∀ x ∈ (es.drop d.params.length).map (fun p => p.2.2.lift K), x.WF Δ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have hp' := List.mem_of_mem_drop hp
    exact (Shape.lift_wf (hK p hp')).2 (hgw p hp')
  have hlab := hc.argsEq hls hlen (hargs.subst hΔ W)
  rw [← List.map_take, ← List.map_drop] at hlab
  have hnd : CtorNondeg cn ((es.drop d.params.length).map (fun p => p.2.2.lift K)) := by
    rcases heta with h | ⟨p, hp, hnb⟩
    · exact .inr h
    · refine .inl ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, fun hb => hnb ?_⟩
      exact (hgw p (List.mem_of_mem_drop hp)).eq_bot_of_isBot
        ((Shape.lift_isBot (hK p (List.mem_of_mem_drop hp))).1 hb)
  have hXw : TShape.WF Δ (Shape.T (n := K+1) (.ctor cn ls
      (((es.map (·.1)).take d.params.length).map (·.subst σ))
      (((es.map (·.1)).drop d.params.length).map (·.subst σ))
      ((es.drop d.params.length).map (fun p => p.2.2.lift K)))) :=
    ⟨hlab.refl_l, by simp, hfvw, hnd⟩
  have hXnb : ¬ (Shape.T (n := K+1) (.ctor cn ls
      (((es.map (·.1)).take d.params.length).map (·.subst σ))
      (((es.map (·.1)).drop d.params.length).map (·.subst σ))
      ((es.drop d.params.length).map (fun p => p.2.2.lift K)))).2.IsBot := id
  obtain ⟨Dc, hDcI, hDcT, hDcS⟩ := ctorLeaf_codeE hΔ W hc hls hlen hrel hargs hg hdom hK
    (by simpa [List.map_map, Function.comp_def] using hXw)
  have hDcS' : Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
      (Subst.dflt.consList (es.map (·.1.subst σ)))) (.appN (.const cn ls) (es.map (·.1.subst σ)))
      (Shape.T (n := K+1) (.ctor cn ls (((es.map (·.1)).take d.params.length).map (·.subst σ))
        (((es.map (·.1)).drop d.params.length).map (·.subst σ))
        ((es.drop d.params.length).map (fun p => p.2.2.lift K)))) := by
    simpa [List.map_map, Function.comp_def] using hDcS
  generalize hX : Shape.T (n := K+1) (.ctor cn ls
      (((es.map (·.1)).take d.params.length).map (·.subst σ))
      (((es.map (·.1)).drop d.params.length).map (·.subst σ))
      ((es.drop d.params.length).map (fun p => p.2.2.lift K))) = X at hXw hXnb hDcS'
  have hXl : X.1 = K + 1 := by rw [← hX]
  have hgl : ∀ p ∈ es, p.2.WF Δ ∧ p.2.1 ≤ X.1 :=
    fun p hp => ⟨hgw p hp, hXl ▸ Nat.le_succ_of_le (hK p hp)⟩
  have hargsσ : ArgsEq Δ (ctorArgTys d c ls) ([] ++ (es.map fun p => (p.1.subst σ, p.2)).map (·.1))
      ([] ++ (es.map fun p => (p.1.subst σ, p.2)).map (·.1)) := by
    simpa [Function.comp_def] using hargs.subst hΔ W
  obtain ⟨hw, hcT⟩ := onePath_spec hTs _ [] [] (es.map fun p => (p.1.subst σ, p.2)) X rfl
    (by simp [hel]) rfl hΔ hargsσ
    (fun p hp => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact hgl a ha) hXw hXnb
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ (Rs := ctorArgTys d c ls) (pre := [])
    (L := es) (f := fun p => p.1.subst σ) (g := Prod.snd) (leaf := X) hel hgl
  have hXent : X.entries = [] := by rw [← hX]; rfl
  have hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) (onePath (ctorArgTys d c ls) [] (es.map fun p => (p.1.subst σ, p.2)) X) := by
    refine CurriedI.of_paths hcT fun path out hf hl => ?_
    have hl' := onePath_follow_len _ _ _ _ hXent path out hf
    have hout := onePath_follow_prefix hf hl'
    rw [List.take_of_length_le (by rw [hEl]; omega)] at hout
    subst hout
    rw [onePath_leafOf _ _ _ _ (by simp [hel]), hEtm, List.nil_append, List.nil_append]
    subst hX
    refine .inr ⟨hrel, K, ls, _, _, _, rfl, ?_, hfvw, ?_⟩
    · simpa [List.map_take, List.map_drop, Function.comp_def] using hlab.refl_l
    · have h1 := Forall₂.drop d.params.length hEinp
      rw [← List.map_drop] at h1
      refine Forall₂.map_left_iff.2 ?_
      have h2 := Forall₂.map_left_iff.1 h1
      exact Forall₂.imp h2 fun p hp y _ hy =>
        (TShape.lift_le_self hΔ (hK p (List.mem_of_mem_drop hp))
          (hgw p (List.mem_of_mem_drop hp))).trans hΔ hy
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r a => ∀ hr : r < es.length,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    es.length fun r hr => by
      obtain ⟨a, ha⟩ := hdom r hr; exact ⟨a, fun _ => ha⟩
  have hstage {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (ctorArgTys d c ls) []
      (es.map fun p => (p.1.subst σ, p.2)) X).take pre.length) :
      pathStage pre = Subst.dflt.consList ((es.take pre.length).map (·.1.subst σ)) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathStage, List.map_take, hEtm, ← List.map_take]
  have hval {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (ctorArgTys d c ls) []
      (es.map fun p => (p.1.subst σ, p.2)) X).take pre.length) (i : Nat) :
      (Valuation.ofList ((es.take pre.length).map (·.2)) i).LE Δ (pathVal pre i) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathVal, List.map_take, List.map_take]
    exact Valuation.ofList_le (Forall₂.take' r hEinp) i
  have hconst : Interp Δ Γ (.const cn ls) σ ρ
      (onePath (ctorArgTys d c ls) [] (es.map fun p => (p.1.subst σ, p.2)) X) := by
    refine .ctorConst (dom := fun path => D (path.length - 1)) (dcod := fun _ => Dc) hc hδ hi hls
      hlen hcs hw (fun path pre e hf => ?_) (fun path pre e hf => ?_) (fun path es' hf hl => ?_)
      (fun path es' hf hl => ?_) (.refl hw)
    rotate_left 2
    · have hl' := onePath_follow_len _ _ _ _ hXent path es' hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by have := hEl; have := hel; simp at hl this ⊢; omega)] at hout
      subst hout
      rw [pathStage, pathVal, hEtm]
      exact hDcI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hEinp i
    · have hl' := onePath_follow_len _ _ _ _ hXent path es' hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by have := hEl; have := hel; simp at hl this ⊢; omega)] at hout
      subst hout
      rw [onePath_leafOf _ _ _ _ (by simp [hel]), pathStage, hEtm]
      exact ⟨hDcT, hDcS'⟩
    · obtain ⟨hr, h1, -, hp⟩ := onePath_follow_snoc hXent hf
      have hr' : pre.length < es.length := by simpa [hEl] using hr
      rw [hp, Nat.add_sub_cancel, hstage h1]
      exact ((hD pre.length hr') hr').1.mono_val hΔ fun i _ _ => hval h1 i
    · obtain ⟨hr, h1, h2, hp⟩ := onePath_follow_snoc hXent hf
      have hr' : pre.length < es.length := by simpa [hEl] using hr
      rw [hp, Nat.add_sub_cancel, hstage h1]
      obtain ⟨-, hty, hsl⟩ := (hD pre.length hr') hr'
      obtain ⟨htm, k, hk, hinp⟩ := hEr pre.length hr hr'
      rw [h2, htm, hinp]
      exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans (hgl _ (List.getElem_mem _)).2 hk), hsl.2⟩
  have := onePath_interp' hTs hΔ W hXw hXnb (ctorArgTys d c ls) [] [] es rfl hel rfl
    (by simpa using hargs) (fun p hp => ⟨hg p hp, (hgl p hp).2⟩) (by simpa using hconst)
  subst hX
  refine ⟨K, _, by simpa using this, hfvw, ?_, Dc,
    by simpa [List.map_map, Function.comp_def] using hDcI, hDcT,
    by simpa [List.map_map, Function.comp_def] using hDcS', fun h1 _ _ _ W₂ _ hargs₂ hpar hin₂ => ?_⟩
  · refine forall₂_map_right.2 (Forall₂.of_refl fun p hp => ?_)
    exact TShape.LE.le_lift hΔ (hK p (List.mem_of_mem_drop hp)) (hgw p (List.mem_of_mem_drop hp))
  · have hel' : es.length = d.params.length + c.fields.length := by simpa using hel
    have := ctorCodeX hΔ W hc hls hlen hrel h1 hargs hg hdom hK
      (by simpa [List.map_map, Function.comp_def] using hXw) W₂ hargs₂ hpar
      (fun r hr => hin₂ r hr _ _)
    simpa [List.map_map, List.map_take, List.map_drop, Function.comp_def] using this

/-- **`ctorApp_interp`, with each argument's input given with it**: a constructor applied to
arguments with typed inputs has the constructor shape at the arguments' labels, with fields above
the field inputs, among its approximants, when its instance is informative. -/
theorem ctorApp_interp' {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {es : List (VExpr × TShape)}
    (heta : ¬IsEtaCtor cn ∨ ∃ x ∈ (es.drop d.params.length).map (·.2), ¬x.2.IsBot)
    (hargs : ArgsEq Γ (ctorArgTys d c ls) (es.map (·.1)) (es.map (·.1)))
    (hg : ∀ p ∈ es, Interp Δ Γ p.1 σ ρ p.2)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2) :
    ∃ K fv, Interp Δ Γ (.appN (.const cn ls) (es.map (·.1))) σ ρ
        (Shape.T (n := K+1) (.ctor cn ls (((es.map (·.1)).take d.params.length).map (·.subst σ))
          (((es.map (·.1)).drop d.params.length).map (·.subst σ)) fv)) ∧
      (∀ x ∈ fv, x.WF Δ) ∧
      List.Forall₂ (fun p x => p.2.LE Δ x.T) (es.drop d.params.length) fv ∧
      ∃ Dc, Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (Subst.dflt.consList ((es.map (·.1)).map (·.subst σ))) (Valuation.ofList (es.map (·.2))) Dc ∧
        Dc.HasType Δ .type ∧
        Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
          (Subst.dflt.consList ((es.map (·.1)).map (·.subst σ))))
          (.appN (.const cn ls) ((es.map (·.1)).map (·.subst σ)))
          (Shape.T (n := K+1) (.ctor cn ls (((es.map (·.1)).take d.params.length).map (·.subst σ))
            (((es.map (·.1)).drop d.params.length).map (·.subst σ)) fv)) :=
  let ⟨K, fv, h1, h2, h3, Dc, h4, h5, h6, _⟩ := ctorApp_interpN hΔ W hc hδ hi hls hlen hrel
    (heta.imp id fun ⟨_, hx, hnb⟩ => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact ⟨p, hp, fun e => hnb (e ▸ Shape.isBot_bot)⟩) hargs hg hdom
  ⟨K, fv, h1, h2, h3, Dc, h4, h5, h6⟩

theorem forall₂_trans' {α β γ : Type _} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (h : ∀ a b c, R a b → S b c → T a c) :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
      List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ → List.Forall₂ T l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h _ _ _ h₁ h₂) (forall₂_trans' h t₁ t₂)

/-- **A constructor at arguments with semantic typings at its instantiated telescope**, whose codes
are types, has, at an informative instance, a constructor shape at the arguments' labels whose
fields are above any given approximants of the field arguments, when the constructor is not a
structure's with η or one of those approximants is not `⊥`. -/
theorem ctorApp_teleN {Γ Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {args : List VExpr}
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    (hsound : ∀ r < (ctorArgTys d c ls).length, SoundTyT Γ (args.getD r default)
      ((teleEntry (ctorArgTys d c ls) r).subst (Subst.dflt.consList (args.take r))))
    (hpin : ∀ r < (ctorArgTys d c ls).length,
      (teleEntry (ctorArgTys d c ls) r).Pinned (teleCtx (ctorArgTys d c ls) r))
    {ys : List TShape} (hys : ys.length = args.length)
    (hy : ∀ r < args.length, Interp Δ Γ (args.getD r default) σ ρ (ys.getD r TShape.bot))
    (heta : ¬IsEtaCtor cn ∨
      ∃ r, d.params.length ≤ r ∧ r < ys.length ∧ (ys.getD r TShape.bot).2 ≠ .bot) :
    ∃ K fv, Interp Δ Γ (.appN (.const cn ls) args) σ ρ
        (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (·.subst σ)) fv)) ∧
      (∀ x ∈ fv, x.WF Δ) ∧
      List.Forall₂ (fun y x => y.LE Δ x.T) (ys.drop d.params.length) fv ∧
      ∃ xs Dc, xs.length = args.length ∧
        (∀ r < args.length, Interp Δ Γ (args.getD r default) σ ρ (xs.getD r TShape.bot)) ∧
        Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (Subst.dflt.consList (args.map (·.subst σ))) (Valuation.ofList xs) Dc ∧
        Dc.HasType Δ .type ∧
        Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
          (Subst.dflt.consList (args.map (·.subst σ))))
          (.appN (.const cn ls) (args.map (·.subst σ)))
          (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
            ((args.drop d.params.length).map (·.subst σ)) fv)) ∧
        (T.ctors = [c] → ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ → ∀ {args₂ : List VExpr},
          ArgsEq Γ₂ (indArgTys d T ls) args₂ args₂ →
          (args₂.take d.params.length).map (·.subst σ₂) = (args.take d.params.length).map (·.subst σ) →
          (∀ r < d.params.length, Interp Δ Γ₂ (args₂.getD r default) σ₂ ρ₂ (xs.getD r TShape.bot)) →
          ∃ Dc', Interp Δ Γ₂ (.appN (.const T.name ls) args₂) σ₂ ρ₂ Dc' ∧ Dc'.HasType Δ .type ∧
            Dc'.Slot Δ ((VExpr.appN (.const T.name ls) args₂).subst σ₂)
              (.appN (.const cn ls) (args.map (·.subst σ)))
              (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
                ((args.drop d.params.length).map (·.subst σ)) fv))) := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hTs : ⊢ (ctorArgTys d c ls).reverse := hc.tele' hls
  have hal : args.length = (ctorArgTys d c ls).length := hargs.1
  obtain ⟨xs, hxl, hxI, hxle, hxD⟩ := tele_inputsT hAdm hTs hargs hsound hpin
    args.length (Nat.le_of_eq hal) ys hys hy
  have hz1 : (args.zip xs).map (·.1) = args := List.map_fst_zip (by omega)
  have hz2 : (args.zip xs).map (·.2) = xs := List.map_snd_zip (by omega)
  have hzl : (args.zip xs).length = args.length := by simp [hxl]
  have hget : ∀ r (hr : r < (args.zip xs).length),
      (args.zip xs)[r] = (args.getD r default, xs.getD r TShape.bot) := by
    intro r hr
    simp only [List.getElem_zip, List.getD]
    rw [List.getElem?_eq_getElem (by simp at hr; omega), List.getElem?_eq_getElem (by simp at hr; omega)]
    rfl
  have heta' : ¬IsEtaCtor cn ∨ ∃ p ∈ (args.zip xs).drop d.params.length, p.2.2 ≠ .bot := by
    rcases heta with h | ⟨r, hr1, hr2, hnb⟩
    · exact .inl h
    · right
      have hr3 : r < (args.zip xs).length := by rw [hzl]; omega
      refine ⟨(args.zip xs)[r], ?_, ?_⟩
      · have e : (args.zip xs)[r] = ((args.zip xs).drop d.params.length)[r - d.params.length]'
            (by simp only [List.length_drop]; omega) := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [e]; exact List.getElem_mem _
      · rw [hget r hr3]
        intro hb
        exact hnb (TShape.le_bot hΔ hb (forall₂_getD (a := TShape.bot) (b := TShape.bot) hxle r
          (by omega)))
  obtain ⟨K, fv, hI, hfw, hfle, Dc, hDcI, hDcT, hDcS, hcode⟩ := ctorApp_interpN hΔ W hc hδ hi hls
    hlen hrel heta' (es := args.zip xs) (by rw [hz1]; exact hargs)
    (fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
      rw [hget r hr]; exact hxI r (by omega))
    (fun r hr => by
      obtain ⟨a, h1, h2, h3⟩ := hxD r (by omega)
      have e1 : ((args.zip xs).take r).map (fun p => p.1.subst σ) = (args.take r).map (·.subst σ) := by
        rw [List.map_take]; congr 1
        rw [show (fun p : VExpr × TShape => p.1.subst σ) = (·.subst σ) ∘ (·.1) from rfl,
          ← List.map_map, hz1, List.map_take]
      have e2 : ((args.zip xs).take r).map (·.2) = xs.take r := by rw [List.map_take, hz2]
      rw [e1, e2, hget r hr]
      exact ⟨a, h1, h2, h3⟩)
  rw [hz1] at hI hDcS hcode
  rw [hz1, hz2] at hDcI
  refine ⟨K, fv, hI, hfw, ?_, xs, Dc, hxl, hxI, hDcI, hDcT, hDcS,
    fun h1 _ _ _ W₂ _ hargs₂ hpar hin₂ => hcode h1 W₂ hargs₂ ?_ ?_⟩
  rotate_left
  · rw [hpar, List.map_take, List.map_take]; congr 1
    rw [show (fun p : VExpr × TShape => p.1.subst σ) = (·.subst σ) ∘ (·.1) from rfl,
      ← List.map_map, hz1]
  · intro r hr h₂ h
    have := hin₂ r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at this
    rw [hget r h]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < xs.length by
      simp at h; omega)] using this
  have h1 : List.Forall₂ (TShape.LE Δ) (ys.drop d.params.length) (xs.drop d.params.length) :=
    Forall₂.drop d.params.length hxle
  have h2 : List.Forall₂ (fun x y => x.LE Δ y.T) (xs.drop d.params.length) fv := by
    rw [← hz2, ← List.map_drop]
    exact Forall₂.map_left_iff.2 hfle
  exact forall₂_trans' (fun _ _ _ h h' => h.trans hΔ h') h1 h2

/-- **A constructor at arguments with semantic typings at its instantiated telescope** has, at
an informative instance, a constructor shape at the arguments' labels whose fields are above any
given approximants of the field arguments. -/
theorem ctorApp_tele {Γ Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {args : List VExpr} {ys : List TShape}
    (heta : ¬IsEtaCtor cn ∨ ∃ y ∈ ys.drop d.params.length, ¬y.2.IsBot)
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    (hsound : ∀ r < (ctorArgTys d c ls).length, SoundTy Γ (args.getD r default)
      ((teleEntry (ctorArgTys d c ls) r).subst (Subst.dflt.consList (args.take r))))
    (htyped : ∀ r < (ctorArgTys d c ls).length,
      TypedAt Γ ((teleEntry (ctorArgTys d c ls) r).subst (Subst.dflt.consList (args.take r))) .type)
    (hpin : ∀ r < (ctorArgTys d c ls).length,
      (teleEntry (ctorArgTys d c ls) r).Pinned (teleCtx (ctorArgTys d c ls) r))
    (hys : ys.length = args.length)
    (hy : ∀ r < args.length, Interp Δ Γ (args.getD r default) σ ρ (ys.getD r TShape.bot)) :
    ∃ K fv, Interp Δ Γ (.appN (.const cn ls) args) σ ρ
        (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (·.subst σ)) fv)) ∧
      (∀ x ∈ fv, x.WF Δ) ∧
      List.Forall₂ (fun y x => y.LE Δ x.T) (ys.drop d.params.length) fv ∧
      ∃ xs Dc, xs.length = args.length ∧
        (∀ r < args.length, Interp Δ Γ (args.getD r default) σ ρ (xs.getD r TShape.bot)) ∧
        Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (Subst.dflt.consList (args.map (·.subst σ))) (Valuation.ofList xs) Dc ∧
        Dc.HasType Δ .type ∧
        Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
          (Subst.dflt.consList (args.map (·.subst σ))))
          (.appN (.const cn ls) (args.map (·.subst σ)))
          (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
            ((args.drop d.params.length).map (·.subst σ)) fv)) ∧
        (T.ctors = [c] → ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ → ∀ {args₂ : List VExpr},
          ArgsEq Γ₂ (indArgTys d T ls) args₂ args₂ →
          (args₂.take d.params.length).map (·.subst σ₂) = (args.take d.params.length).map (·.subst σ) →
          (∀ r < d.params.length, Interp Δ Γ₂ (args₂.getD r default) σ₂ ρ₂ (xs.getD r TShape.bot)) →
          ∃ Dc', Interp Δ Γ₂ (.appN (.const T.name ls) args₂) σ₂ ρ₂ Dc' ∧ Dc'.HasType Δ .type ∧
            Dc'.Slot Δ ((VExpr.appN (.const T.name ls) args₂).subst σ₂)
              (.appN (.const cn ls) (args.map (·.subst σ)))
              (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
                ((args.drop d.params.length).map (·.subst σ)) fv))) :=
  ctorApp_teleN hAdm hc hδ hi hls hlen hrel hargs
    (fun r hr => .of (hsound r hr) (htyped r hr)) hpin hys hy (heta.imp id fun ⟨y, hy', hnb⟩ => by
      obtain ⟨i, hi', e⟩ := List.getElem_of_mem hy'
      have hi'' : d.params.length + i < ys.length := by simp at hi'; omega
      refine ⟨d.params.length + i, by omega, hi'', ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'', Option.getD_some,
        ← List.getElem_drop, e]
      all_goals first | exact hi' | exact fun h => hnb (h ▸ Shape.isBot_bot))

end Lean4Lean.Labelled
