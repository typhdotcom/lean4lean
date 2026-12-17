import Lean4Lean.Theory.Typing.Labelled.RecIotaSound

/-!
# Projections

`soundTy_proj`: a projection's approximants are typed at its type. An approximant of `e` is below
one that is a constructor shape named by `e`, typed at an inductive code whose field code reaches,
along the shape's earlier fields, a code whose domain types the field and approximates the field's
type at the shape's labels (`Reach.interp`). The labels are `e`'s projections (`ProjNamed`), so
that approximant is one of the projection's type.
-/

namespace Lean4Lean.Labelled
open VExpr

variable [LModel]

/-- **Below a constant applied to arguments**, `spine_invI` without a typing of the arguments
along the telescope: an informative approximant reads each argument at a λ-shape's label, which
the application's clause types it at. -/
theorem spine_invI' {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Ts : List VExpr} (O : CurriedIOut out Ts) (Oc : CurriedICompat out Ts) (hTs : ⊢ Ts.reverse)
    {Γ Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} (W : SubstEq Δ σ σ Γ) {f : VExpr}
    (hbase : ∀ {m}, Interp Δ Γ f σ ρ m → ∃ c, c.WF Δ ∧ CurriedI out Δ [] [] Ts c ∧ m.LE Δ c) :
    ∀ (pre : List VExpr), pre.length ≤ Ts.length →
      ∀ {m : TShape}, Interp Δ Γ (.appN f pre) σ ρ m → m.2 ≠ .bot →
        ∃ c xs, c.WF Δ ∧ (∀ x ∈ xs, x.WF Δ) ∧ List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) pre xs ∧
          ArgsEq Δ (Ts.take pre.length) (pre.map (·.subst σ)) (pre.map (·.subst σ)) ∧
          CurriedI out Δ (pre.map (·.subst σ)) xs (Ts.drop pre.length) c ∧ m.LE Δ c := by
  intro pre
  induction pre using snoc_induction with
  | nil =>
    intro _ m hm _
    obtain ⟨c, hw, hc, hle⟩ := hbase hm
    exact ⟨c, [], hw, by simp, .nil, by simpa using ArgsEq.nil, by simpa using hc, hle⟩
  | snoc pre a ih =>
    intro hk m hm hnb
    simp only [List.length_append, List.length_singleton] at hk ⊢
    rw [appN_append_singleton] at hm
    have hkl : pre.length < Ts.length := by omega
    have hsplit : Ts.take pre.length ++ Ts[pre.length] :: Ts.drop (pre.length + 1) = Ts := by
      rw [← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    cases hm with
    | bot => exact absurd rfl hnb
    | @app _ _ _ _ _ _ n g x y A₀ hFi hxa hev hle hty =>
      obtain ⟨c', xs, hwc', hxs, hargs', hpre, hc', hlec'⟩ := ih (by omega) hFi (fun h => nomatch h)
      rw [List.drop_eq_getElem_cons hkl] at hc'
      have hc0 := hc'
      rcases hc' with hb | ⟨n', A', g', rfl, hA', hg'⟩
      · cases TShape.le_bot hΔ hb hlec'
      have hdom := hlec'.lam_dom
      have hcov := hlec'.lam_decomp hΔ hwc' (TEvaluates.refl hwc'.2.2.1)
      have hev' := (TEvaluates.trans hΔ hcov hev).retype hdom
      have ha0 : Δ ⊢ a.subst σ : A₀ := by
        have := hty hΔ (.id hΔ) (by simpa using W)
        simpa using this
      have haσ : Δ ⊢ a.subst σ : Ts[pre.length].subst (Subst.dflt.consList (pre.map (·.subst σ))) :=
        (hdom.trans hA').defeqDF ha0
      obtain ⟨c'', hw'', hc'', hle''⟩ := CurriedI.eval O Oc hTs hsplit hΔ hpre hxs hwc' hc0 hxa.wf
        haσ hev'
      obtain ⟨_, hR⟩ := tele_entry (hsplit ▸ hTs)
      refine ⟨c'', xs ++ [_], hw'', fun x hx => ?_, Forall₂.append_single hargs' hxa, ?_,
        by simpa using hc'', hle.trans hΔ hle''⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact hxs x hx
        · cases List.mem_singleton.1 hx; exact hxa.wf
      · rw [List.take_succ_eq_append_getElem hkl, List.map_append, List.map_singleton]
        exact hpre.snoc hR haσ

/-- **Below a type former applied to its arguments**, an informative approximant is below an
inductive shape at the arguments read at the stage, whose field code approximates the field
telescope at approximants of the arguments. -/
theorem le_indAtomF_of_interp' {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) {Γ Δ : List VExpr} (hΔ : ⊢ Δ)
    {σ ρ} (W : SubstEq Δ σ σ Γ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length) {m : TShape}
    (hm : Interp Δ Γ (.appN (.const s ls) args) σ ρ m) (hnb : m.2 ≠ .bot) :
    ∃ xs fc, (∀ x ∈ xs, x.WF Δ) ∧ List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) args xs ∧
      ArgsEq Δ (indArgTys d T ls) (args.map (·.subst σ)) (args.map (·.subst σ)) ∧
      Interp Δ (indArgTys d T ls).reverse (indFields T ls)
        (Subst.dflt.consList (args.map (·.subst σ))) (Valuation.ofList xs) fc ∧
      fc.HasType Δ .type ∧ m.LE Δ (TShape.indAtomF s ls (args.map (·.subst σ)) fc) := by
  obtain ⟨c, xs, -, hxs, hI, hA, hc, hle⟩ := spine_invI' (indOutF_curriedOut hT hls hlen)
    (indOutF_compat hT hls hlen) (hT.argTele hls) hΔ W (fun hm => by
      rcases Interp.indConst_data hT hm with hb | ⟨-, -, cs, dom, fcs, D, hle⟩
      · exact ⟨TShape.bot, TShape.WF.bot (n := 0),
          CurriedI.bot (indOutF_curriedOut hT hls hlen) (n := 0), TShape.bot_le' hb⟩
      · exact ⟨cs, D.wf, D.curriedF hT hls hlen, hle⟩) args (by omega) hm hnb
  rw [hargs, List.drop_length] at hc
  rw [hargs, List.take_of_length_le (Nat.le_refl _)] at hA
  obtain ⟨fc, h1, h2, h3⟩ := hc
  exact ⟨xs, fc, hxs, hI, hA, h1, h2, hle.trans hΔ h3⟩

/-- **A code reached from an approximant of a telescope is an approximant of the rest of it**, at
the stage and valuation extended by the labels and inputs it was reached along: each step is a
lookup in a Π-shape's graph (`sound_graph_lookup`), `skip` starts over from `⊥`, and `join` is
directedness. -/
theorem TShape.Reach.interp {Δ : List VExpr} (hΔ : ⊢ Δ) {dt : List VExpr → VExpr} {B : VExpr}
    {pre p ls vs r} (h : TShape.Reach Δ dt pre p ls vs r) :
    ∀ {Ps Fs ps : List VExpr} {xs : List TShape}, ls.length ≤ Fs.length →
      ⊢ (Ps ++ Fs).reverse → (∃ v, (Ps ++ Fs).reverse ⊢ B : .sort v) →
      SubstEq Δ (Subst.dflt.consList (ps ++ ls)) (Subst.dflt.consList (ps ++ ls))
        (Ps ++ Fs.take ls.length).reverse →
      (∀ x ∈ xs ++ vs, x.WF Δ) →
      Interp Δ Ps.reverse (.foralls Fs B) (Subst.dflt.consList ps) (Valuation.ofList xs) p →
      Interp Δ (Ps ++ Fs.take ls.length).reverse (.foralls (Fs.drop ls.length) B)
        (Subst.dflt.consList (ps ++ ls)) (Valuation.ofList (xs ++ vs)) r := by
  -- the rest of the telescope is typed after any prefix of it
  have hty {Ps Fs : List VExpr} (n : Nat) (hc : ⊢ (Ps ++ Fs).reverse)
      (hB : ∃ v, (Ps ++ Fs).reverse ⊢ B : .sort v) :
      ∃ u, (Ps ++ Fs.take n).reverse ⊢ .foralls (Fs.drop n) B : .sort u := by
    obtain ⟨v, hB⟩ := hB
    have e : (Ps ++ Fs).reverse = (Fs.drop n).reverse ++ (Ps ++ Fs.take n).reverse := by
      rw [← List.reverse_append, List.append_assoc, List.take_append_drop]
    rw [e] at hc hB
    exact foralls_typed (Fs.drop n) hc hB
  induction h with
  | nil =>
    intro Ps Fs ps xs _ _ _ _ _ hp
    simpa using hp
  | @cons pre n A B' d g l v q ls vs r hA hev hrest ih =>
    intro Ps Fs ps xs hlen hc hB W hxs hp
    obtain ⟨F, Fs', rfl⟩ : ∃ F Fs', Fs = F :: Fs' := by
      cases Fs with | nil => simp at hlen | cons F Fs' => exact ⟨F, Fs', rfl⟩
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    -- the stage's head
    have W' : SubstEq Δ (Subst.dflt.consList (ps ++ [l])) (Subst.dflt.consList (ps ++ [l]))
        (Ps ++ [F]).reverse := by
      have := W
      rw [show ps ++ l :: ls = (ps ++ [l]) ++ ls by simp, Subst.consList_append,
        show Ps ++ (F :: Fs').take (l :: ls).length = (Ps ++ [F]) ++ Fs'.take ls.length by simp,
        List.reverse_append] at this
      exact VEnv.Ctx.SubstEq.dropList (by simp; omega) (by simp; omega) this
    have hl : Δ ⊢ l : F.subst (Subst.dflt.consList ps) := by
      rw [Subst.consList_concat] at W'
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at W'
      obtain _ | ⟨_, _, h⟩ := W'
      exact h.hasType.1
    have Wp : SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps) Ps.reverse := by
      rw [Subst.consList_concat] at W'
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at W'
      obtain _ | ⟨W'', _, _⟩ := W'
      exact W''
    have hcF : ⊢ (F :: Ps.reverse) := by
      have : ⊢ (Fs'.reverse ++ F :: Ps.reverse) := by simpa using hc
      exact ⟨(onCtx_append_right this).1, (onCtx_append_right this).2⟩
    obtain ⟨_, hFty⟩ := hty (Fs := F :: Fs') (Ps := Ps) 0 hc hB
    -- the code's graph covers the lookup
    simp only [VExpr.foralls] at hp
    cases hp with
    | forallE hAint hd hwf hNV hbody hle hAt hBt =>
      obtain ⟨hPiLab, -, hcov⟩ := hle.forallE_decomp hΔ hwf (.refl hwf.2.2.2.1)
      have hev' := hev.trans hΔ hcov
      have hwxs : ∀ x ∈ xs, x.WF Δ := fun x hx => hxs x (List.mem_append_left _ hx)
      have hv : v.WF Δ := hxs v (List.mem_append_right _ (List.mem_cons_self ..))
      obtain ⟨_, hF⟩ := hAt
      obtain ⟨_, hFs'⟩ := hBt
      have hq := sound_graph_lookup hcF hF hFs' hΔ Wp hbody hv (Valuation.ofList_wf hwxs)
        (hPiLab.1.symm.defeqDF hl) hPiLab.1 hev'
      rw [← Subst.consList_concat, ← Valuation.ofList_concat] at hq
      have := ih (Ps := Ps ++ [F]) (Fs := Fs') (ps := ps ++ [l]) (xs := xs ++ [v]) hlen
        (by simpa using hc) (by simpa using hB) (by simpa using W)
        (by intro x hx; exact hxs x (by simpa using hx)) (by simpa using hq)
      simpa using this
  | @skip pre p l v ls vs r hrest ih =>
    intro Ps Fs ps xs hlen hc hB W hxs hp
    obtain ⟨F, Fs', rfl⟩ : ∃ F Fs', Fs = F :: Fs' := by
      cases Fs with | nil => simp at hlen | cons F Fs' => exact ⟨F, Fs', rfl⟩
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    have := ih (Ps := Ps ++ [F]) (Fs := Fs') (ps := ps ++ [l]) (xs := xs ++ [v]) hlen
      (by simpa using hc) (by simpa using hB) (by simpa using W)
      (by intro x hx; exact hxs x (by simpa using hx)) .bot
    simpa using this
  | @join pre p l v ls vs r r' h₁ h₂ hcomp ih₁ ih₂ =>
    intro Ps Fs ps xs hlen hc hB W hxs hp
    have I₁ := ih₁ hlen hc hB W hxs hp
    have I₂ := ih₂ hlen hc hB W hxs hp
    obtain ⟨_, hT⟩ := hty (Ps := Ps) (Fs := Fs) (l :: ls).length hc hB
    have hctx : ⊢ (Ps ++ Fs.take (l :: ls).length).reverse := by
      have e : (Ps ++ Fs).reverse = (Fs.drop (l :: ls).length).reverse ++
          (Ps ++ Fs.take (l :: ls).length).reverse := by
        rw [← List.reverse_append, List.append_assoc, List.take_append_drop]
      rw [e] at hc
      exact onCtx_append_right hc
    exact ((hT.dir hctx).1.join hΔ W (Valuation.ofList_wf hxs) I₁ I₂).2

/-- **Substitution in the term, the constructive direction, from the substituted term's own
typing and pinning** rather than the substitution's: every clause's `Γ'`-level premise is read off
the typing of `t[θ]` (`Basic.lean`'s inversions) or its `Pinned` conditions. -/
theorem Interp.of_substTerm' {Δ Γ : List VExpr} {t : VExpr} {τ ρ' m} (hΔ : ⊢ Δ)
    (H : Interp Δ Γ t τ ρ' m) {Γ' : List VExpr} {θ σ ρ} {T : VExpr} (hΓ' : ⊢ Γ')
    (hT : Γ' ⊢ t.subst θ : T) (hP : (t.subst θ).Pinned Γ') (hAdm : Adm Δ Γ' σ ρ)
    (hτ : τ = θ.comp σ)
    (hθ : ∀ {{i A'}}, Lookup Γ i A' → Interp Δ Γ' (θ i) σ ρ (ρ' i)) :
    Interp Δ Γ' (t.subst θ) σ ρ m := by
  induction H generalizing Γ' θ σ ρ T with
  | bot => exact .bot
  | bvar hlk h1 => exact (hθ hlk).mono hΔ h1
  | sort h1 => exact .sort h1
  | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
  | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
  | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
  | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | app _ _ hev h1 _ ihF iha =>
    subst hτ
    rw [← subst_subst] at hev
    obtain ⟨⟨_, _, hF⟩, _, ha⟩ := hT.app_regular hΓ' (.inl rfl)
    obtain ⟨hpin, hPF, hPa⟩ := hP
    have IF := ihF hΓ' hF hPF hAdm rfl hθ
    exact .app IF (iha hΓ' ha hPa hAdm rfl hθ) hev h1 (hpin hAdm IF)
  | @lam _ _ _ _ _ _ _ A _ hA hd hwf hNV hbody h1 hAt ihA ihbody =>
    subst hτ
    rw [← subst_subst] at hwf h1
    obtain ⟨⟨u, hAθ⟩, _, hb⟩ := hT.lam_regular hΓ' (.inl rfl)
    obtain ⟨hAty, hPA, hPb⟩ := hP
    have hΓ'A : ⊢ (A.subst θ :: Γ') := ⟨hΓ', _, hAθ⟩
    have IA := ihA hΓ' hAθ hPA hAdm rfl hθ
    refine .lam IA hd hwf hNV (fun e he => ?_) h1 ⟨u, hAθ⟩
    have We : SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A.subst θ :: Γ') :=
      .cons hAdm.stage hAθ (by show Δ ⊢ e.tm ≡ e.tm : (A.subst θ).subst σ; exact (hwf.2.2.1.1 e he).2.1)
    have hAdm' : Adm Δ (A.subst θ :: Γ') (σ.cons e.tm) (ρ.push e.inp.T) :=
      Adm.cons hAdm We hΓ' IA ⟨hNV e he, hAty.2.1 hAdm IA⟩
    refine ihbody e he hΓ'A hb hPb hAdm' Subst.lift_comp_cons.symm (fun {_ _} hlk => ?_)
    cases hlk with
    | zero => exact .bvar .zero (.refl (hwf.2.2.1.1 e he).2.2.1)
    | succ hlk =>
      show Interp Δ _ (θ _).lift _ _ _
      rw [lift_eq_lift']
      exact weak' (l := .skip .refl) (σ' := σ.cons e.tm) (ρ' := ρ.push e.inp.T) hΓ' (hθ hlk)
        (.skip .refl) (fun _ => rfl)
  | @forallE _ _ _ _ _ _ _ A B hA hd hwf hNV hbody h1 hAt hBt ihA ihbody =>
    subst hτ
    rw [Subst.comp_lift, ← subst_subst, ← subst_subst] at hwf h1
    obtain ⟨⟨u, hAθ⟩, v, hBθ⟩ := hT.forallE_regular (.inl rfl)
    obtain ⟨hAty, hPA, hPB⟩ := hP
    have hΓ'A : ⊢ (A.subst θ :: Γ') := ⟨hΓ', _, hAθ⟩
    have IA := ihA hΓ' hAθ hPA hAdm rfl hθ
    refine .forallE IA hd hwf hNV (fun e he => ?_) h1 ⟨u, hAθ⟩ ⟨v, hBθ⟩
    have We : SubstEq Δ (σ.cons e.tm) (σ.cons e.tm) (A.subst θ :: Γ') :=
      .cons hAdm.stage hAθ (by show Δ ⊢ e.tm ≡ e.tm : (A.subst θ).subst σ; exact (hwf.2.2.2.1.1 e he).2.1)
    have hAdm' : Adm Δ (A.subst θ :: Γ') (σ.cons e.tm) (ρ.push e.inp.T) :=
      Adm.cons hAdm We hΓ' IA ⟨hNV e he, hAty.2.1 hAdm IA⟩
    refine ihbody e he hΓ'A hBθ hPB hAdm' Subst.lift_comp_cons.symm (fun {_ _} hlk => ?_)
    cases hlk with
    | zero => exact .bvar .zero (.refl (hwf.2.2.2.1.1 e he).2.2.1)
    | succ hlk =>
      show Interp Δ _ (θ _).lift _ _ _
      rw [lift_eq_lift']
      exact weak' (l := .skip .refl) (σ' := σ.cons e.tm) (ρ' := ρ.push e.inp.T) hΓ' (hθ hlk)
        (.skip .refl) (fun _ => rfl)
  | proj _ hy hc h1 ih =>
    subst hτ
    obtain ⟨_, he⟩ := hT.proj_regular hΓ' (.inl rfl)
    exact .proj (ih hΓ' he hP hAdm rfl hθ) hy hc h1

omit [LModel] in
theorem Subst.consList_ge {σ : Subst} : ∀ (L : List VExpr) (j : Nat),
    (σ.consList L) (L.length + j) = σ j
  | [], j => by simp [Subst.consList]
  | b :: L, j => by
    show ((σ.cons b).consList L) _ = _
    rw [show (b :: L).length + j = L.length + (j + 1) by simp; omega, Subst.consList_ge L (j+1)]
    rfl

omit [LModel] in
theorem Subst.consList_agree {σ σ' : Subst} : ∀ (L : List VExpr) {n : Nat},
    (∀ j < n, σ j = σ' j) → ∀ i < L.length + n, (σ.consList L) i = (σ'.consList L) i
  | [], _, h, i, hi => by simpa [Subst.consList] using h i (by simpa using hi)
  | b :: L, n, h, i, hi => by
    show ((σ.cons b).consList L) i = ((σ'.cons b).consList L) i
    refine Subst.consList_agree L (n := n + 1) (fun j hj => ?_) i (by simp at hi; omega)
    cases j with
    | zero => rfl
    | succ j => exact h j (by omega)

omit [LModel] in
/-- Terms and approximants related pointwise, at a stage and valuation built from them. -/
theorem forall₂_consList_ofList {P : VExpr → TShape → Prop} (σ : Subst) :
    ∀ {L : List VExpr} {xs : List TShape}, List.Forall₂ P L xs →
      ∀ i < L.length, P ((σ.consList L) i) ((Valuation.ofList xs) i)
  | [], [], .nil, i, hi => by simp at hi
  | a :: L, x :: xs, .cons hax h, i, hi => by
    show P (((σ.cons a).consList L) i) _
    have hl := Lean4Lean.List.Forall₂.length_eq h
    by_cases hi' : i < L.length
    · have := forall₂_consList_ofList (σ.cons a) h i hi'
      have e : Valuation.ofList (x :: xs) i = Valuation.ofList xs i := by
        simp only [Valuation.ofList, List.reverse_cons]
        rw [List.getElem?_append_left (by simp; omega)]
      rw [e]; exact this
    · have hiL : i = L.length := by simp at hi; omega
      subst hiL
      have e1 : ((σ.cons a).consList L) L.length = a := by
        have := Subst.consList_ge (σ := σ.cons a) L 0
        simp only [Nat.add_zero] at this
        rw [this]; rfl
      have e2 : Valuation.ofList (x :: xs) L.length = x := by
        simp only [Valuation.ofList, List.reverse_cons]
        rw [List.getElem?_append_right (by simp; omega)]
        simp [hl]
      rw [e1, e2]; exact hax

/-- An informative approximant of an application has an informative approximant of its head. -/
theorem Interp.head_of_appN {Δ Γ : List VExpr} {f : VExpr} {σ ρ} :
    ∀ (args : List VExpr) {m : TShape}, Interp Δ Γ (.appN f args) σ ρ m → m.2 ≠ .bot →
      ∃ m₀ : TShape, m₀.2 ≠ .bot ∧ Interp Δ Γ f σ ρ m₀ := by
  intro args
  induction args using snoc_induction with
  | nil => intro m hm hnb; exact ⟨m, hnb, by simpa using hm⟩
  | snoc args a ih =>
    intro m hm hnb
    rw [appN_append_singleton] at hm
    cases hm with
    | bot => exact absurd rfl hnb
    | app hF => exact ih hF (fun h => nomatch h)

/-- A type former with an informative approximant is a specified one. -/
theorem IndSpec.of_interp {Δ Γ : List VExpr} {s : Name} {ls : List VLevel} {d t σ ρ}
    {m : TShape} (hs : LModel.env.inducts s = some (d, t)) (H : Interp Δ Γ (.const s ls) σ ρ m)
    (hnb : m.2 ≠ .bot) : ∃ T, IndSpec s d t T := by
  cases H with
  | bot => exact absurd rfl hnb
  | const _ hi => cases hi.symm.trans hs
  | indConst hT' =>
    have e := hT'.inducts.symm.trans hs
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, hT'⟩
  | ctorConst _ _ hi => cases hi.symm.trans hs
  | recConst _ _ hi => cases hi.symm.trans hs
  | quotConst hq => cases (hq.inducts _ quot_mem).symm.trans hs
  | mkConst hq => cases (hq.inducts _ quotMk_mem).symm.trans hs
  | liftConst hq => cases (hq.inducts _ quotLift_mem).symm.trans hs

/-- The domain of an approximant of a Π-type is an approximant of its domain. -/
theorem Interp.dom_of_forallE {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {A B : VExpr} {σ ρ} {q : TShape}
    (H : Interp Δ Γ (.forallE A B) σ ρ q) : Interp Δ Γ A σ ρ q.dom := by
  cases H with
  | bot => rename_i n; cases n <;> exact .bot
  | forallE hA _ _ _ _ hle =>
    obtain ⟨n, s⟩ := q
    cases n with | zero => cases s <;> exact .bot | succ n
    cases s with
    | forallE A' B' d' g' => exact hA.mono hΔ (hle.forallE_dom hΔ)
    | _ => exact .bot

/-- **A projection is semantically typed at its type**, at one approximant of its subject. -/
theorem soundTy_proj_at {Γ : List VExpr} (hΓ : ⊢ Γ) {s d t T c f k ls As I e}
    (h1 : LModel.env.inducts s = some (d, t)) (h2 : d.types[t]? = some T) (h3 : T.ctors = [c])
    (h4 : c.fields[k]? = some f) (h5 : ∀ l ∈ ls, l.WF LModel.U) (h6 : ls.length = d.uvars)
    (h7 : As.length = d.params.length) (h8 : I.length = T.indices.length)
    (_he : Γ ⊢ e : .appN (.const s ls) (As ++ I))
    (hPT : Γ ⊢ c.projType ls s k As e : .sort (f.level.inst ls))
    (ihe : SoundTy Γ e (.appN (.const s ls) (As ++ I)))
    (ihPT : SoundTy Γ (c.projType ls s k As e) (.sort (f.level.inst ls)))
    (hPin : (c.projType ls s k As e).Pinned Γ)
    {Δ σ ρ} (hAdm : Adm Δ Γ σ ρ) {m x y : TShape} (hx : Interp Δ Γ e σ ρ x)
    (hy : x.fields[k]? = some y)
    (hcl : ∀ cn ls ps d t T c, x.ctorHead = some (cn, ls, ps) → CtorSpec cn d t T c →
      ∀ j ≤ k, d.ProjAllowed c ls j) (hle : m.LE Δ y) :
    ∃ m' a, Interp Δ Γ (.proj s k e) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (c.projType ls s k As e) σ ρ a ∧
      TShape.Slot Δ ((c.projType ls s k As e).subst σ) a ((VExpr.proj s k e).subst σ) m' := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  -- saturate the subject: a constructor shape named by it
  obtain ⟨x', ae, hx', hxx', hae, hSl⟩ := ihe hAdm hx
  obtain ⟨n₁, s₁⟩ := x
  cases n₁ with | zero => cases s₁ <;> simp [TShape.fields] at hy | succ n₁
  cases s₁ with
  | ctor cn ls₁ ps₁ fl₁ fv₁ => ?_
  | _ => simp [TShape.fields] at hy
  obtain ⟨j, ls', ps', fl', fv', rfl, hlab₁, -⟩ := TShape.ctor_le hΔ hxx'
  obtain ⟨y', hy', hyy'⟩ := hxx'.field hΔ hy
  have hcl' := TShape.projOK_le hΔ hy hxx' hcl
  have hty := hSl.1.hasType
  -- the type's approximant is an inductive code
  have hnbx : (Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')).2 ≠ .bot := fun h => nomatch h
  have hnba : ae.2 ≠ .bot := fun h => hnbx (hty.bot_r hΔ h)
  obtain ⟨m₀, hm₀, hm₀I⟩ := Interp.head_of_appN _ hae hnba
  obtain ⟨T₀, hT₀⟩ := IndSpec.of_interp h1 hm₀I hm₀
  cases hT₀.type.symm.trans h2
  have hT := hT₀
  have hargs : (As ++ I).length = (indArgTys d T ls).length := by simp [h7, h8]
  obtain ⟨xs, fc₀, hxsw, hXs, hAΔ, hfcI, hfcT, hlea⟩ :=
    le_indAtomF_of_interp' hT h5 h6 hΔ W hargs hae hnba
  rcases TShape.le_indAtomF hΔ hlea with hb | ⟨ka, ls₂, as₂, fc₂, rfl, hl₂, hfc₂⟩
  · exact absurd hb hnba
  have hty₀ := hty
  cases hty with
  | @ctor _ _ _ _ _ _ _ _ _ _ _ d₁ t₁ T₁ c₁ hw hwi hfcT₂ hc hn hpl hrel =>
  obtain ⟨rfl, rfl, rfl⟩ := hT.unique (hn ▸ hc.1.ind)
  obtain rfl : c = c₁ := by have := hc.1.mem; rw [h3] at this; exact (List.mem_singleton.1 this).symm
  have hnz := hcl' cn ls' ps' d t T c rfl hc
  -- the shape's labels
  obtain ⟨-, -, d₀, t₀, T₀', c₀, hc₀, hls', -, hlen', hp', -, hfl', -, Wf'⟩ := hw.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₀
  have hfvl : fv'.length = fl'.length := hw.2.1
  have hk : k < fv'.length := by
    have := (List.getElem?_eq_some_iff.1 hy').1; simpa [TShape.fields] using this
  have hne : c.fields ≠ [] := fun h => by simp [h] at h4
  obtain ⟨l, hl⟩ : ∃ l, fl'[k]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  -- the parameters: the shape's, the code's and the type's
  obtain ⟨hlv, hps⟩ := hpl h3 hne
  have hls₂ : ∀ l ∈ ls₂, l.WF LModel.U := by obtain ⟨-, -, _, _, _, -, h, -⟩ := hl₂; exact h
  have hp2 := hl₂.params hT
  have hAσ : (As.map (·.subst σ)).length = d.params.length := by simp [h7]
  rw [List.map_append, List.take_left' hAσ] at hp2
  have hp2' := SubstEq.instL_congr hΔ hls₂ hls' (forall₂_equiv_symm hlv) hT.params_tele
    (by rw [List.map_reverse]; exact hp2)
  rw [List.map_reverse] at hp2'
  have Wps := hps.trans hΔ hp2'
  have heq' : List.Forall₂ (· ≈ ·) ls' ls := forall₂_equiv_trans hlv hl₂.2.1
  have hte : ctorTele d c ls' = ((c.fields.map (·.type)).map (·.instL ls')).reverse ++
      (d.params.map (·.instL ls')).reverse := by
    simp [ctorTele, ctorArgTys, List.map_append, List.reverse_append]
  have Wmix : SubstEq Δ (Subst.dflt.consList (ps' ++ fl'))
      (Subst.dflt.consList (As.map (·.subst σ) ++ fl')) (ctorTele d c ls') := by
    rw [hte, Subst.consList_append, Subst.consList_append]
    rw [hte, Subst.consList_append] at Wf'
    exact SubstEq.splice Wps (by simpa using hfl') Wf'
  have hlabX : CtorLabelEq Δ cn ls' ps' fl' cn ls (As.map (·.subst σ)) fl' :=
    ⟨rfl, heq', d, t, T, c, hc, hls', h5, hlen', hp', hAσ, hfl', hfl', Wmix⟩
  have Wp : SubstEq Δ (Subst.dflt.consList (As.map (·.subst σ)))
      (Subst.dflt.consList (As.map (·.subst σ))) (d.params.map (·.instL ls)).reverse := by
    have := (hT.argsEq h5 h6 hAΔ).params hT
    rwa [List.map_append, List.take_left' hAσ] at this
  -- the shape's fields, typed and named along the code's field code
  cases hSl.1 with
  | base hnb => exact absurd trivial hnb
  | @ind _ _ _ _ _ _ _ qs _ _ hlen hreach hnamed hpn =>
  obtain ⟨q, hq⟩ : ∃ q, qs[k]? = some q :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; simpa [TShape.fields] using hk)⟩
  have hfl : (Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')).fieldLabels = fl' := rfl
  obtain ⟨hR, -⟩ := hreach cn ls' ps' d t T c rfl hc h3 k y' q l hy' hq hl
  have hN := hnamed cn ls' ps' d t T c rfl hc h3 k y' q l hy' hq hl
  have hPN := hpn (e.subst σ) rfl
  -- the subject's projections are the labels, at the type's parameters
  have hL : ∀ i ≤ k, ∃ l', fl'[i]? = some l' ∧
      Δ ⊢ .proj s i (e.subst σ) ≡ l' : c.fieldTy ls (As.map (·.subst σ)) (fl'.take i) := by
    intro i hi
    obtain ⟨li, hli⟩ : ∃ li, fl'[i]? = some li := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have H := hPN cn ls' ps' d t T c rfl hc h3 Δ .id hΔ (SubstEq.id hΔ)
      i li hli fun j hj => hnz j (by omega)
    simp only [VExpr.subst_id] at H
    rw [hn] at H
    exact ⟨li, hli, (hlabX.field hΔ hc hli hli).1.defeqDF H⟩
  have Wpf := hT.projs_fields h3 h5 hΔ Wp k (by omega) fun i hi => hL i (by omega)
  -- the code reached from the type's own field code
  have hfc₀w : fc₀.WF Δ := hfcI.wf
  obtain ⟨q₀, hR₀, hqq₀⟩ : ∃ q₀, TShape.Reach Δ (c.fieldTy ls' ps') [] fc₀ (fl'.take k)
      ((Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')).fields.take k) q₀ ∧ q.LE Δ q₀ := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [List.take_zero] at hR ⊢
      cases hR.nil_eq
      exact ⟨fc₀, .nil, hfc₂⟩
    · refine ⟨q, hR.mono_code hΔ ?_ hfc₂ hfc₀w, .refl (hR.wf hΔ hfcT₂.wf.1)⟩
      intro h0; rw [List.take_eq_nil_iff] at h0
      rcases h0 with h0 | h0
      · exact hk0 h0
      · subst h0; simp at hl
  -- which approximates the rest of the field telescope
  -- the field code, read over the parameters only
  have hxl : xs.length = d.params.length + T.indices.length := by
    have := Lean4Lean.List.Forall₂.length_eq hXs; simp [h7, h8] at this; omega
  have hPsC : ⊢ (d.params.map (·.instL ls)).reverse := by
    have := hT.params_tele.instL h5
    simpa [List.map_reverse] using this
  obtain ⟨_, hFT⟩ := hT.fields_typed0 h5 h3
  rw [indFields_eq_liftN h3] at hfcI
  have hfcI0 : Interp Δ (d.params.map (·.instL ls)).reverse
      (.foralls (c.fields.map (·.type.instL ls)) (.sort (.succ .zero)))
      (Subst.dflt.consList (As.map (·.subst σ))) (Valuation.ofList (xs.take d.params.length)) fc₀ := by
    refine Interp.of_liftN_base (Is := T.indices.map (·.instL ls)) (is := I.map (·.subst σ))
      (ys := xs.drop d.params.length) hΔ hPsC hFT (by simp [h8]) (by simp [hxl]) ?_ ?_
    · have := hAΔ.2.2
      simpa [indArgTys, List.map_append, List.reverse_append] using this
    · rw [List.take_append_drop]
      simpa [indArgTys, List.map_append, List.reverse_append] using hfcI
  replace hfcI := hfcI0
  have hXs' : List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) As (xs.take d.params.length) := by
    have := Forall₂.take' d.params.length hXs
    rwa [List.take_left' h7] at this
  have hctx : ⊢ (d.params.map (·.instL ls) ++ c.fields.map (·.type.instL ls)).reverse := by
    have := (hT.fields h3).instL h5
    simpa [List.map_append, List.map_reverse, List.map_map, Function.comp_def] using this
  have hxs' : ∀ z ∈ xs.take d.params.length ++
      (Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')).fields.take k, z.WF Δ := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hxsw z (List.mem_of_mem_take hz)
    · exact (TShape.fields_wf (x := Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')) hw z
        (List.mem_of_mem_take hz)).1
  have hctxk : (d.params.map (·.instL ls) ++ (c.fields.map (·.type.instL ls)).take
      (fl'.take k).length).reverse = ((c.fields.take k).map (·.type.instL ls)).reverse ++
        (d.params.map (·.instL ls)).reverse := by
    rw [List.length_take, Nat.min_eq_left (by omega), List.reverse_append, List.map_take]
  have hq₀ := hR₀.interp hΔ (B := .sort (.succ .zero)) (Ps := d.params.map (·.instL ls))
    (Fs := c.fields.map (·.type.instL ls)) (ps := As.map (·.subst σ)) (xs := xs.take d.params.length)
    (by simp; omega) hctx ⟨_, VEnv.HasType.sort (l := .succ .zero) trivial⟩
    (by rw [hctxk]; exact (Wpf.symm hΔ).left) hxs' hfcI
  rw [hctxk, List.length_take, Nat.min_eq_left (by omega),
    List.drop_eq_getElem_cons (by simp; omega)] at hq₀
  have hdom := Interp.dom_of_forallE hΔ hq₀
  simp only [List.getElem_map] at hdom
  obtain ⟨hkf, rfl⟩ := List.getElem?_eq_some_iff.1 h4
  -- at the stage of the type's parameters and the subject's projections
  have hdom₁ := Interp.stage hΔ (hT.field_ctx h3 h5 k) (hT.field_entry h3 h5 h4) (Wpf.symm hΔ) hdom
  have hL' : (As ++ VExpr.projs s k e).map (·.subst σ) =
      As.map (·.subst σ) ++ VExpr.projs s k (e.subst σ) := by simp
  have hlenk : (((c.fields.take k).map (·.type.instL ls)).reverse ++
      (d.params.map (·.instL ls)).reverse).length =
      (As.map (·.subst σ) ++ VExpr.projs s k (e.subst σ)).length := by
    simp [VExpr.projs, h7]; omega
  have W2 : SubstEq Δ (Subst.dflt.consList (As.map (·.subst σ) ++ VExpr.projs s k (e.subst σ)))
      ((Subst.dflt.comp σ).consList ((As ++ VExpr.projs s k e).map (·.subst σ)))
      (((c.fields.take k).map (·.type.instL ls)).reverse ++ (d.params.map (·.instL ls)).reverse) := by
    rw [hL']
    refine (SubstEq.congr_l (fun i hi => ?_) Wpf.left).symm hΔ
    exact Subst.consList_agree _ (n := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) i
      (by rw [← hlenk]; simpa using hi)
  have hdom₂ := Interp.stage hΔ (hT.field_ctx h3 h5 k) (hT.field_entry h3 h5 h4) W2 hdom₁
  -- the subject's fields approximate its projections
  have hP₂ : List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) (VExpr.projs s k e)
      ((Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')).fields.take k) := by
    refine Forall₂.of_getElem' (by simp [VExpr.projs, TShape.fields]; omega) fun i h1 h2 => ?_
    simp only [VExpr.projs, List.getElem_map, List.getElem_range, List.getElem_take]
    have hi := List.getElem?_eq_getElem (l := (Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')).fields)
      (i := i) (by simp [TShape.fields] at h2 ⊢; omega)
    have hwi := (TShape.fields_wf (x := Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')) hw _
      (List.mem_of_getElem? hi)).1
    have hik : i < k := by simp [VExpr.projs] at h1; omega
    exact .proj hx' hi (fun _ _ _ _ _ _ _ h1 h2 j hj => hcl' _ _ _ _ _ _ _ h1 h2 j (by omega))
      (.refl hwi)
  have hpt : c.projType ls s k As e =
      (c.fields[k].type.instL ls).subst (Subst.dflt.consList (As ++ VExpr.projs s k e)) := by
    simp [VConstructor.projType, List.getOpt_eq_getElem?, List.getElem?_eq_getElem hkf]
  have hPTI : Interp Δ Γ (c.projType ls s k As e) σ ρ q₀.dom := by
    rw [hpt] at hPT hPin ⊢
    refine Interp.of_substTerm' hΔ hdom₂ hΓ hPT hPin hAdm (Subst.consList_comp _ _ _).symm
      fun {i _} hlk => forall₂_consList_ofList _ (Forall₂.append' hXs' hP₂) i ?_
    have := hlk.lt
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_take] at this
    simp [VExpr.projs, h7]; omega
  -- saturate the type's approximant, and name the field there
  obtain ⟨c₁, s₀, hc₁, hqc₁, hs₀, -⟩ := ihPT hAdm hPTI
  have hc₁W := ihPT.codeAt hAdm hc₁
  have hc₁T := ihPT.isType hAdm hc₁
  have hqd := (TShape.dom_mono hΔ hqq₀ (hR₀.code hΔ hfcT)).1
  have hN₁ := hN.mono_r hΔ (hqd.trans hΔ hqc₁) hc₁T
  obtain ⟨l', hl', Hk⟩ := hL k (Nat.le_refl _)
  cases hl.symm.trans hl'
  have HPT := hT.projType_field h3 h5 hΔ Wp h4 (by omega) fun i hi => hL i (by omega)
  rw [VConstructor.projType_subst] at hc₁W
  have hN₂ := hN₁.defeq hΔ hc₁W ((TyEq.step HPT).symm.defeqDF Hk.symm)
  have hwy' := (TShape.fields_wf (x := Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv')) hw _
    (List.mem_of_getElem? hy')).1
  refine ⟨y', c₁, .proj hx' hy' hcl' (.refl hwy'), hle.trans hΔ hyy', hc₁, hN₂, ?_⟩
  rw [VConstructor.projType_subst]; exact hc₁W

/-- **A projection is semantically typed at its type.** -/
theorem soundTy_proj {Γ : List VExpr} (hΓ : ⊢ Γ) {s d t T c f k ls As I e}
    (h1 : LModel.env.inducts s = some (d, t)) (h2 : d.types[t]? = some T) (h3 : T.ctors = [c])
    (h4 : c.fields[k]? = some f) (h5 : ∀ l ∈ ls, l.WF LModel.U) (h6 : ls.length = d.uvars)
    (h7 : As.length = d.params.length) (h8 : I.length = T.indices.length)
    (he : Γ ⊢ e : .appN (.const s ls) (As ++ I))
    (hPT : Γ ⊢ c.projType ls s k As e : .sort (f.level.inst ls))
    (ihe : SoundTy Γ e (.appN (.const s ls) (As ++ I)))
    (ihPT : SoundTy Γ (c.projType ls s k As e) (.sort (f.level.inst ls)))
    (hPin : (c.projType ls s k As e).Pinned Γ) :
    SoundTy Γ (.proj s k e) (c.projType ls s k As e) := by
  intro Δ σ ρ hAdm m hm
  cases hm with
  | bot =>
    exact ⟨.bot, .bot, .bot, TShape.bot_le' rfl, .bot, .bot (.bot (.bot (.sort rfl))), .bot⟩
  | proj hx hy hcl hle =>
    exact soundTy_proj_at hΓ h1 h2 h3 h4 h5 h6 h7 h8 he hPT ihe ihPT hPin hAdm hx hy hcl hle

/-- **`projDF` is sound**: the projections read the same fields off the same approximants, and
are typed by `soundTy_proj`. -/
theorem sound_projDF {Γ : List VExpr} (hΓ : ⊢ Γ) {s d t T c f k ls As I e e'}
    (h1 : LModel.env.inducts s = some (d, t)) (h2 : d.types[t]? = some T) (h3 : T.ctors = [c])
    (h4 : c.fields[k]? = some f) (h5 : ∀ l ∈ ls, l.WF LModel.U) (h6 : ls.length = d.uvars)
    (h7 : As.length = d.params.length) (h8 : I.length = T.indices.length) {A'}
    (he : Γ ⊢ e ≡ e' : .appN (.const s ls) (As ++ I))
    (hPT : Γ ⊢ c.projType ls s k As e ≡ A' : .sort (f.level.inst ls))
    (ihe : Sound Γ e e' (.appN (.const s ls) (As ++ I)))
    (ihPT : Sound Γ (c.projType ls s k As e) A' (.sort (f.level.inst ls))) :
    Sound Γ (.proj s k e) (.proj s k e') (c.projType ls s k As e) := by
  refine ⟨fun Δ σ ρ hAdm m => ⟨fun h => ?_, fun h => ?_⟩,
    soundTy_proj hΓ h1 h2 h3 h4 h5 h6 h7 h8 he.hasType.1 hPT.hasType.1 ihe.ty ihPT.ty ihPT.pin,
    ihe.pin, ihe.pin'⟩
  · cases h with
    | bot => exact .bot
    | proj hx hy hc hle => exact .proj ((ihe.eq hAdm).1 hx) hy hc hle
  · cases h with
    | bot => exact .bot
    | proj hx hy hc hle => exact .proj ((ihe.eq hAdm).2 hx) hy hc hle

end Lean4Lean.Labelled
