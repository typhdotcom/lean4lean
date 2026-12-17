import Lean4Lean.Theory.Typing.Labelled.Soundness

/-! # The quotient's rule

`Quot.lift f h (Quot.mk r a) ≡ f a` is sound (`quot_soundEq`). Below `Quot.lift` applied to its
arguments every approximant is one of `f a` at the element label of the major premise's `qmk`
input (`quot_to`): a `Quot.lift` shape is a curried graph whose saturated applications are
approximants of `f a` (`liftOut`), and the major premise's `qmk` input is below `Quot.mk r a`'s, so
its label is `a`'s. Conversely, below `f a` is the one-path `Quot.lift` shape at the binders'
slots, with the `qmk` shape of `a`'s slot as the major premise's input (`quot_from`); at a
proposition that input is `⊥` and the label is `a` itself. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## Saturated `Quot.lift` applications -/

/-- What a saturated `Quot.lift` application offers at arguments `p` and inputs `xs`: `⊥`, or an
approximant of `f a` at a witness `a`. -/
def liftOut (u : VLevel) (ls : List VLevel) (Δ p : List VExpr) (xs : List TShape) (m : TShape) :
    Prop :=
  m.2 = .bot ∨ ArgsEq Δ (liftArgTys ls) p p ∧ ∃ a, LiftWitness Δ u p xs a ∧
    Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0)) (liftStage p a)
      (Valuation.ofList (liftList xs)) m

/-- Above a `qmk` shape is a `qmk` shape at equal labels whose element is above. -/
theorem TShape.qmk_le {Δ : List VExpr} (hΔ : ⊢ Δ) {y : TShape} {k} {ls : List VLevel}
    {as : List VExpr} {z : Shape k}
    (h : (Shape.T (n := k+1) (.qmk ls as z)).LE Δ y) :
    ∃ j ls' as' z', y = Shape.T (n := j+1) (.qmk ls' as' z') ∧ MkLabelEq Δ ls as ls' as' ∧
      TShape.LE Δ z.T z'.T := by
  obtain ⟨n, t⟩ := y
  obtain ⟨M, hkM, hnM, h2⟩ := TShape.LE.src_succ (t := t) h
  cases n with
  | zero => cases t <;> cases h2
  | succ n =>
    cases t with
    | qmk ls' as' z' =>
      exact ⟨n, ls', as', z', rfl, h2.1,
        (TShape.LE.def hΔ hkM (Nat.le_of_succ_le_succ hnM)).2 h2.2⟩
    | _ => cases h2

theorem qmkVal_le {Δ : List VExpr} (hΔ : ⊢ Δ) {x x' : TShape} (h : x.LE Δ x') :
    (qmkVal x).LE Δ (qmkVal x') := by
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => exact TShape.bot_le' rfl
  | succ n =>
    cases s with
    | qmk ls as y =>
      obtain ⟨j, ls', as', z', rfl, -, hz⟩ := TShape.qmk_le hΔ h
      exact hz
    | _ => exact TShape.bot_le' rfl

theorem liftList_le {Δ : List VExpr} (hΔ : ⊢ Δ) {xs xs' : List TShape}
    (h : List.Forall₂ (TShape.LE Δ) xs xs') :
    List.Forall₂ (TShape.LE Δ) (liftList xs) (liftList xs') :=
  Forall₂.append' (Forall₂.take' 5 h)
    (.cons (qmkVal_le hΔ (Forall₂.getD' (TShape.LE.refl (TShape.WF.bot (n := 0))) h 5)) .nil)

section
variable (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
  (hl : ∀ l ∈ ls, l.WF LModel.U)
include hq hls hl

/-- A witness is typed at the path's type. -/
theorem LiftWitness.typed {Δ : List VExpr} (hΔ : ⊢ Δ) {ts : List VExpr} {xs : List TShape}
    {a : VExpr} (hts : ArgsEq Δ (liftArgTys ls) ts ts) (W : LiftWitness Δ u ts xs a) :
    ∃ t0, ts[0]? = some t0 ∧ Δ ⊢ a : t0 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := list_six (hts.1.trans length_liftArgTys)
  refine ⟨t0, rfl, ?_⟩
  rcases W with ⟨_, k, ls', as, y, _, hm⟩ | ⟨_, A, hA, ha⟩
  · obtain ⟨-, -, -, -, -, -, -, W'⟩ := hm.symm hΔ
    cases W' with | cons _ _ hh => exact hh.hasType.1
  · cases hA; exact ha

/-- The leaf's stage at related arguments. -/
theorem liftStage_congr {Δ : List VExpr} (hΔ : ⊢ Δ) {p p' : List VExpr} {xs : List TShape}
    {a : VExpr} (hp : ArgsEq Δ (liftArgTys ls) p p') (W : LiftWitness Δ u p xs a) :
    SubstEq Δ (liftStage p a) (liftStage p' a) (quotCtx ls).reverse := by
  obtain ⟨t0, ht0, ha⟩ := W.typed hq hls hl hΔ (hp.left)
  obtain ⟨t0', t1, t2, t3, t4, t5, rfl⟩ := list_six (hp.1.trans length_liftArgTys)
  obtain ⟨s0, s1, s2, s3, s4, s5, rfl⟩ := list_six (hp.2.1.trans length_liftArgTys)
  cases ht0
  have h5 : ArgsEq Δ ((liftArgTys ls).take 5) [t0, t1, t2, t3, t4] [s0, s1, s2, s3, s4] := by
    have e : liftArgTys ls = (liftArgTys ls).take 5 ++ (liftArgTys ls).drop 5 :=
      (List.take_append_drop ..).symm
    have := (e ▸ hp).takeLen
    simpa [liftTy0, quotTy0] using this
  have hte := lift_take5_tele (hq.liftArgTele hl)
  rw [liftStage_eq, liftStage_eq, quotCtx_eq, List.reverse_append]
  exact .cons h5.2.2 (alpha_typed hls hte) ha

/-- **`Quot.lift`'s saturated applications form a family of curried graphs.** -/
theorem liftOut_curriedOut : CurriedIOut (liftOut u ls) (liftArgTys ls) where
  bot := .inl (by cases ‹Nat› <;> rfl)
  mono {Δ p xs m m'} hΔ hle h := by
    rcases h with hb | ⟨hp, a, hW, hI⟩
    · exact .inl (TShape.le_bot hΔ hb hle)
    · exact .inr ⟨hp, a, hW, hI.mono hΔ hle⟩
  lift {Δ p xs m K} hΔ hK _ h := by
    rcases h with hb | ⟨hp, a, hW, hI⟩
    · exact .inl (show Shape.lift K m.2 = .bot by rw [hb]; exact Shape.lift_bot)
    · exact .inr ⟨hp, a, hW, Interp.lift hΔ hK hI⟩
  join {Δ p xs n x y} hΔ hxs _ _ _ hx hy := by
    rcases hx with hb | ⟨hp, a, hW, hI⟩
    · have : x = .bot := hb; subst this; rwa [Shape.bot_join]
    rcases hy with hb | ⟨-, a', hW', hI'⟩
    · have : y = .bot := hb; subst this; rw [Shape.join_bot]
      exact .inr ⟨hp, a, hW, hI⟩
    obtain ⟨hst, -⟩ := LiftWitness.pair hq hls hl hΔ hp
      (Forall₂.of_refl fun x hx => TShape.Compat.of_common_upper hΔ (hxs x hx) (.refl (hxs x hx))
        (.refl (hxs x hx))) hW hW'
    have hctx := hq.quotCtxTele hls hl
    have hB := hq.body_typed hls hl
    have hI'' := hI'.stage hΔ hctx hB (hst.symm hΔ)
    have hj := ((VEnv.IsDefEq.dir hctx hB).1.join hΔ hst.left
      (Valuation.ofList_wf (liftList_wf hxs)) hI hI'').2
    exact .inr ⟨hp, a, hW, TShape.join_T ▸ hj⟩
  subst {Δ Θ τ p xs m} hΘ V h := by
    rcases h with hb | ⟨hp, a, hW, hI⟩
    · exact .inl (show Shape.subst m.2 τ = .bot by rw [hb]; exact Shape.subst_bot)
    refine .inr ⟨hp.subst hΘ V, a.subst τ, hW.subst hΘ V, ?_⟩
    have := hI.subst hΘ V
    rwa [← liftStage_map, ← Valuation.ofList_map, ← liftList_map] at this
  congr {Δ p p' xs m} hΔ hp' h := by
    rcases h with hb | ⟨hp, a, hW, hI⟩
    · exact .inl hb
    have hst := liftStage_congr hq hls hl hΔ hp' hW
    refine .inr ⟨⟨hp'.2.1, hp'.2.1, (hp'.2.2.symm hΔ).left⟩, a, ?_,
      hI.stage hΔ (hq.quotCtxTele hls hl) (hq.body_typed hls hl) hst⟩
    obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := list_six (hp'.1.trans length_liftArgTys)
    obtain ⟨s0, s1, s2, s3, s4, s5, rfl⟩ := list_six (hp'.2.1.trans length_liftArgTys)
    rcases hW with ⟨hr, k, ls', as, y, hx, hm⟩ | ⟨hr, A, hA, ha⟩
    · refine .inl ⟨hr, k, ls', as, y, hx, hm.trans hΔ ?_⟩
      have h3 : ArgsEq Δ ((liftArgTys ls).take 2) [t0, t1] [s0, s1] := by
        have e : liftArgTys ls = (liftArgTys ls).take 2 ++ (liftArgTys ls).drop 2 :=
          (List.take_append_drop ..).symm
        have := (e ▸ hp').takeLen
        simpa [liftTy0, quotTy0] using this
      have ha : Δ ⊢ a : t0 := by
        obtain ⟨-, -, -, -, -, -, -, W'⟩ := hm.symm hΔ
        cases W' with | cons _ _ hh => exact hh.hasType.1
      have hu : u.WF LModel.U := hl u (by simp [hls])
      refine ⟨hq, rfl, forall₂_equiv_refl _, by simpa using hu, by simpa using hu, rfl, rfl, ?_⟩
      obtain ⟨_, _, hR⟩ := hq.mkArgTele (ls := [u]) rfl (hl u (by simp [hls]))
      show SubstEq Δ (Subst.dflt.consList ([t0, t1] ++ [a])) (Subst.dflt.consList ([s0, s1] ++ [a]))
        ((mkTy0.map (·.instL [u])).reverse)
      rw [Subst.consList_concat, Subst.consList_concat]
      refine .cons ?_ hR ha
      have e2 : (liftArgTys ls).take 2 = quotArgTys [u] := by subst hls; rfl
      rw [e2] at h3
      exact h3.2.2
    · cases hA
      have hα : Δ ⊢ t0 ≡ s0 : .sort u := by
        have l5 : Lookup (liftArgTys ls).reverse 5 (.sort u) := by
          subst hls
          exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ'
            (lookup_zero' rfl) rfl) rfl) rfl) rfl) rfl
        exact hp'.2.2.lookup l5
      exact .inr ⟨hr, s0, rfl, hα.defeqDF ha⟩
  inp {Δ p xs xs' m} hΔ hx h := by
    rcases h with hb | ⟨hp, a, hW, hI⟩
    · exact .inl hb
    have hmono := hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le (liftList_le hΔ hx) i
    rcases hW with ⟨hr, k, ls', as, y, hx5, hm⟩ | hP
    · obtain ⟨z, hz, hxz⟩ := getElem?_rel hx hx5
      obtain ⟨j, ls'', as'', z', rfl, hm', -⟩ := TShape.qmk_le hΔ hxz
      exact .inr ⟨hp, a, .inl ⟨hr, j, ls'', as'', z', hz, (hm'.symm hΔ).trans hΔ hm⟩, hmono⟩
    · exact .inr ⟨hp, a, .inr hP, hmono⟩


/-- **Saturated `Quot.lift` applications at related arguments and compatible inputs are
compatible**: the stages are related, and `f a` is directed. -/
theorem liftOut_compat : CurriedICompat (liftOut u ls) (liftArgTys ls) := by
  intro Δ p p' xs xs' n x y hΔ hp hxs hw hw' hx hy
  rcases hx with hb | ⟨-, a, hW, hI⟩
  · have : x = .bot := hb; subst this; exact .bot_left
  rcases hy with hb | ⟨-, a', hW', hI'⟩
  · have : y = .bot := hb; subst this; exact .bot_right
  obtain ⟨hst, hV⟩ := LiftWitness.pair hq hls hl hΔ hp hxs hW hW'
  have hctx := hq.quotCtxTele hls hl
  have hB := hq.body_typed hls hl
  have hI'' := hI'.stage hΔ hctx hB (hst.symm hΔ)
  obtain ⟨hle₁, hle₂, hwJ⟩ := zipJoin_bounds hΔ hV (liftList_wf hw) (liftList_wf hw')
  obtain ⟨s, hws, _, hs₁, hs₂⟩ := (VEnv.IsDefEq.dir hctx hB).1 hΔ hst.left
    (Valuation.ofList_wf hwJ) (hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hle₁ i)
    (hI''.mono_val hΔ fun {i _} _ => Valuation.ofList_le hle₂ i)
  exact TShape.Compat.T.1 (.of_common_upper hΔ hws hs₁ hs₂)

/-- A `Quot.lift` shape is a curried graph for `liftOut`. -/
theorem LiftData.curriedOut {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape}
    {dom dcod : List Nat → TShape} {wa} (D : LiftData Δ ls u cs dom dcod wa) :
    CurriedI (liftOut u ls) Δ [] [] (liftArgTys ls) cs := by
  refine CurriedI.of_paths D.curried fun path es hf hlen => ?_
  have hne : es ≠ [] := by rintro rfl; rw [length_liftArgTys] at hlen; cases hlen
  rw [TShape.leafOf_ne_nil _ hne]
  simp only [List.nil_append]
  have hA : ArgsEq Δ ([] ++ (liftArgTys ls).take es.length) ([] ++ es.map (·.tm))
      ([] ++ es.map (·.tm)) :=
    CurriedI.follow_argsEq' (hq.liftArgTele hl) hΔ _ [] rfl ArgsEq.nil D.wf D.curried hf
      (Nat.le_of_eq hlen)
  rw [List.nil_append, List.nil_append, hlen, List.take_of_length_le (Nat.le_refl _)] at hA
  exact .inr ⟨hA, _, D.wit path es hf hlen, D.leaf path es hf hlen⟩

/-- Every approximant of `Quot.lift` is below a curried graph for `liftOut`. -/
theorem liftConst_base {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {σ ρ m}
    (H : Interp Δ Γ (.const ``Quot.lift ls) σ ρ m) :
    ∃ c, c.WF Δ ∧ CurriedI (liftOut u ls) Δ [] [] (liftArgTys ls) c ∧ m.LE Δ c := by
  rcases Interp.liftConst_data hq H with hb | ⟨u', v', cs, dom, dcod, wa, hls', -, -, D, hle⟩
  · exact ⟨TShape.bot, TShape.WF.bot (n := 0),
      CurriedI.bot (liftOut_curriedOut hq hls hl) (n := 0), TShape.bot_le' hb⟩
  · rw [hls] at hls'; cases hls'
    exact ⟨cs, D.wf, D.curriedOut hq hls hl hΔ, hle⟩

end

/-- Every approximant of `Quot.mk` is below a curried `Quot.mk` shape. -/
theorem mkConst_base {Δ Γ : List VExpr} (hq : QuotSpec) {ls : List VLevel} {u : VLevel}
    (hls : ls = [u]) {σ ρ m} (H : Interp Δ Γ (.const ``Quot.mk ls) σ ρ m) :
    ∃ c', c'.WF Δ ∧ CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) c' ∧ m.LE Δ c' := by
  generalize hn : ``Quot.mk = n at H
  cases H with
  | bot =>
    refine ⟨TShape.bot, TShape.WF.bot (n := 0), ?_, TShape.bot_le' rfl⟩
    exact .inl rfl
  | const hδ => subst hn; exact (hq.not_δ quotMk_mem hδ).elim
  | indConst hT => subst hn; exact (hq.not_ind quotMk_mem hT).elim
  | ctorConst hc => subst hn; exact (hq.not_ctor quotMk_mem hc).elim
  | recConst hr => subst hn; exact (hq.not_recG quotMk_mem hr).elim
  | quotConst => exact absurd hn (by decide)
  | liftConst => exact absurd hn (by decide)
  | mkConst _ hls' _ hcs hw _ _ hle =>
    rw [hls] at hls'; cases hls'
    exact ⟨_, hw, hcs, hle⟩


/-! ## The rule's left side, typed under its binders -/

/-- `Quot.mk`'s arguments in the rule: `α r a`. -/
abbrev mkArgs : List VExpr := [.bvar 5, .bvar 4, .bvar 0]

/-- The rule's major premise, `Quot.mk r a`. -/
abbrev mkApp (u : VLevel) : VExpr := .appN (.const ``Quot.mk [u]) mkArgs

/-- `Quot.lift`'s arguments in the rule: `α r β f h (Quot.mk r a)`. -/
abbrev liftArgs (u : VLevel) : List VExpr :=
  [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, mkApp u]

theorem QuotSpec.mk_typed (hq : QuotSpec) {ls : List VLevel} {u : VLevel} (hls : ls = [u])
    (hu : u.WF LModel.U) :
    [] ⊢ .const ``Quot.mk ls : .foralls (mkArgTys ls) (.appN (.const ``Quot ls) [.bvar 2, .bvar 1]) := by
  have h : [] ⊢ .const ``Quot.mk ls : quotMkConst.type.instL ls :=
    .constDF hq.mkC (hq.lsWF hls hu) (hq.lsWF hls hu) (by simp [hls, quotMkConst_type])
      (forall₂_equiv_refl ls)
  rw [quotMkConst_type, instL_foralls'] at h
  subst hls; exact h

section
variable (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
  (hl : ∀ l ∈ ls, l.WF LModel.U)
include hq hls hl

theorem mkArgs_eq : ArgsEq (quotCtx ls).reverse (mkArgTys [u]) mkArgs mkArgs := by
  have hu : u.WF LModel.U := hl u (by simp [hls])
  obtain ⟨⟨⟨-, _, hS⟩, _, hR⟩, _, hA⟩ := hq.mkArgTele (ls := [u]) rfl hu
  subst hls
  refine ⟨rfl, rfl, .cons (.cons (.cons .nil hS (.bvar ?_)) hR (.bvar ?_)) hA (.bvar ?_)⟩
  · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ'
      (lookup_zero' rfl) rfl) rfl) rfl) rfl) rfl
  · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl) rfl
  · exact lookup_zero' rfl

theorem mkApp_typed :
    (quotCtx ls).reverse ⊢ mkApp u : .appN (.const ``Quot [u]) [.bvar 5, .bvar 4] := by
  have hu : u.WF LModel.U := hl u (by simp [hls])
  have h0 := hq.mk_typed (ls := [u]) rfl hu
  have h1 : (quotCtx ls).reverse ⊢ .const ``Quot.mk [u] :
      (VExpr.foralls (mkArgTys [u]) (.appN (.const ``Quot [u]) [.bvar 2, .bvar 1])).subst
        Subst.dflt := by rw [VExpr.closed_subst henv h0]; exact h0.weak0 henv
  have hall := mkArgs_eq hq hls hl
  exact VEnv.HasType.appN_substT (Δ := []) h1 hall.1 (by simpa using hall.2.2)

theorem liftArgs_eq : ArgsEq (quotCtx ls).reverse (liftArgTys ls) (liftArgs u) (liftArgs u) := by
  have hmk := mkApp_typed hq hls hl
  obtain ⟨⟨⟨⟨⟨⟨-, _, h0⟩, _, h1⟩, _, h2⟩, _, h3⟩, _, h4⟩, _, h5⟩ := hq.liftArgTele hl
  subst hls
  refine ⟨rfl, rfl, .cons (.cons (.cons (.cons (.cons (.cons .nil h0 (.bvar ?_)) h1 (.bvar ?_))
    h2 (.bvar ?_)) h3 (.bvar ?_)) h4 (.bvar ?_)) h5 hmk⟩
  · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ'
      (lookup_zero' rfl) rfl) rfl) rfl) rfl) rfl
  · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl) rfl
  · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl
  · exact lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl
  · exact lookup_succ' (lookup_zero' rfl) rfl

end


theorem qmkVal_of_bot {x : TShape} (h : x.2 = .bot) : qmkVal x = TShape.bot := by
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => rfl
  | succ n => cases (h : s = .bot); rfl

/-- The stage the rule's left side reduces at, against the stage itself. -/
theorem liftStage_self {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst} {ls : List VLevel} {u v : VLevel}
    (_hq : QuotSpec) (_hls : ls = [u, v]) (_hl : ∀ l ∈ ls, l.WF LModel.U)
    (W : SubstEq Δ σ σ (quotCtx ls).reverse) {a : VExpr} (ha : Δ ⊢ a ≡ σ 0 : σ 5) :
    SubstEq Δ (liftStage ((liftArgs u).map (·.subst σ)) a) σ (quotCtx ls).reverse := by
  have hW := W
  rw [quotCtx_eq, List.reverse_append] at hW ⊢
  simp only [List.reverse_singleton, List.singleton_append] at hW ⊢
  cases hW with | cons Wt hA _ =>
  have hc : SubstEq Δ σ.tail (Subst.dflt.consList [σ 5, σ 4, σ 3, σ 2, σ 1])
      ((liftArgTys ls).take 5).reverse := by
    refine Labelled.SubstEq.congr_right Wt fun i hi => ?_
    simp only [List.length_reverse, List.length_take, length_liftArgTys] at hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  show SubstEq Δ (liftStage [σ 5, σ 4, σ 3, σ 2, σ 1, (mkApp u).subst σ] a) σ _
  rw [liftStage_eq]
  exact .cons (hc.symm hΔ) hA ha


theorem list_three {α : Type _} : ∀ {l : List α}, l.length = 3 → ∃ a b c, l = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h | [_], h | [_, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _, h => by simp at h

theorem prop_proofIrrel {Δ : List VExpr} {u : VLevel} (hu : u.WF LModel.U)
    (hr : (Univ.mk u).rel = false) {A a b : VExpr} (hA : Δ ⊢ A : .sort u) (ha : Δ ⊢ a : A)
    (hb : Δ ⊢ b : A) : Δ ⊢ a ≡ b : A := by
  have hu0 : u ≈ .zero := VLevel.isZero_iff.1 (by simpa using hr)
  have hs : Δ ⊢ VExpr.sort u ≡ .sort .zero : .sort (.succ u) := .sortDF hu trivial hu0
  exact .proofIrrel (hs.defeqDF hA) ha hb

/-- **Below `Quot.lift` applied to the rule's arguments, every approximant is one of `f a`.** -/
theorem quot_to (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U) {Δ σ ρ} (hAdm : Adm Δ (quotCtx ls).reverse σ ρ) {m : TShape}
    (h : Interp Δ (quotCtx ls).reverse (.appN (.const ``Quot.lift ls) (liftArgs u)) σ ρ m) :
    Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0)) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hΓ := hq.quotCtxTele hls hl
  have hu : u.WF LModel.U := hl u (by simp [hls])
  have hargs := liftArgs_eq hq hls hl
  obtain ⟨c, xs, hwc, hxs, hX, hc, hle⟩ := spine_invI (liftOut_curriedOut hq hls hl)
    (liftOut_compat hq hls hl) (hq.liftArgTele hl) hΔ W
    (fun hm => liftConst_base hq hls hl hΔ hm) (liftArgs u)
    (by rw [length_liftArgTys]; exact Nat.le_refl _)
    (by rw [show (liftArgs u).length = 6 from rfl,
      List.take_of_length_le (by rw [length_liftArgTys]; exact Nat.le_refl _)]; exact hargs) h
  have hc' : liftOut u ls Δ ((liftArgs u).map (·.subst σ)) xs c := by
    have e : (liftArgTys ls).drop (liftArgs u).length = [] :=
      List.drop_of_length_le (by rw [length_liftArgTys]; exact Nat.le_refl _)
    rw [e] at hc; exact hc
  rcases hc' with hb | ⟨-, a, hW, hI⟩
  · exact Interp.of_bot (TShape.le_bot hΔ hb hle)
  obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ :=
    list_six ((Lean4Lean.List.Forall₂.length_eq hX).symm.trans rfl)
  simp only [List.forall₂_cons] at hX
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hX
  -- the major premise's input, against `Quot.mk`'s spine
  have hmk := mkArgs_eq hq hls hl
  obtain ⟨c', ys, -, -, hY, hcm, hle'⟩ := spine_invI
    (hq.mkCurriedOut (ls := [u]) rfl hu (Univ.mk u).rel) (hq.mkCurriedOut_compat rfl hu _)
    (hq.mkArgTele rfl hu) hΔ W (fun hm => mkConst_base hq rfl hm) mkArgs
    (by rw [length_mkArgTys]; exact Nat.le_refl _)
    (by rw [show mkArgs.length = 3 from rfl,
      List.take_of_length_le (by rw [length_mkArgTys]; exact Nat.le_refl _)]; exact hmk) h5
  have hcm' : mkOut [u] (Univ.mk u).rel Δ (mkArgs.map (·.subst σ)) ys c' := by
    have e : (mkArgTys [u]).drop mkArgs.length = [] :=
      List.drop_of_length_le (by rw [length_mkArgTys]; exact Nat.le_refl _)
    rw [e] at hcm; exact hcm
  obtain ⟨y0, y1, y2, rfl⟩ := list_three ((Lean4Lean.List.Forall₂.length_eq hY).symm.trans rfl)
  simp only [List.forall₂_cons] at hY
  obtain ⟨-, -, g2, -⟩ := hY
  -- the leaf's valuation is below the stage's
  have hq5 : (qmkVal x5).LE Δ (ρ 0) := by
    rcases hcm' with hb | ⟨-, k, lsm, as, y, rfl, -, -, hfy⟩
    · rw [qmkVal_of_bot (TShape.le_bot hΔ hb hle')]; exact TShape.bot_le' rfl
    · have := qmkVal_le hΔ hle'
      simp only [List.drop, List.forall₂_cons] at hfy
      exact (this.trans hΔ hfy.1).trans hΔ g2.bvar_le
  have hV : (Valuation.ofList (liftList [x0, x1, x2, x3, x4, x5])).LE Δ (quotCtx ls).reverse ρ := by
    intro i A hlk
    have hi := hlk.lt
    simp only [List.length_reverse, quotCtx_eq, List.length_append, List.length_take,
      length_liftArgTys, List.length_singleton] at hi
    match i, hi with
    | 0, _ => exact hq5
    | 1, _ => exact h4.bvar_le
    | 2, _ => exact h3.bvar_le
    | 3, _ => exact h2.bvar_le
    | 4, _ => exact h1.bvar_le
    | 5, _ => exact h0.bvar_le
  -- the witness's label is the element's
  have ha : Δ ⊢ a ≡ σ 0 : σ 5 := by
    rcases hW with ⟨hr, k, lsq, asq, yq, hx5, hmq⟩ | ⟨hr, A, hA, haA⟩
    · cases hx5
      rcases hcm' with hb | ⟨-, k', lsm, as, y, rfl, hlm, -, -⟩
      · cases TShape.le_bot hΔ hb hle'
      rcases TShape.le_qmk hΔ hle' with hb | ⟨j, ls'', as'', y'', he, hl'', -⟩
      · cases hb
      cases he
      have hm := ((hmq.symm hΔ).trans hΔ hl'').trans hΔ hlm
      obtain ⟨-, -, -, -, -, -, -, W'⟩ := hm
      cases W' with | cons _ _ hh => exact hh
    · cases hA
      have l0 : Lookup (quotCtx ls).reverse 0 (.bvar 5) := by
        rw [quotCtx_eq, List.reverse_append]; exact lookup_zero' rfl
      have l5 : Lookup (quotCtx ls).reverse 5 (.sort u) := by
        subst hls
        exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ'
          (lookup_zero' rfl) rfl) rfl) rfl) rfl) rfl
      exact prop_proofIrrel hu hr (W.lookup l5) haA (W.lookup l0)
  have hst := liftStage_self hΔ hq hls hl W ha
  exact ((hI.mono hΔ hle).mono_val hΔ hV).stage hΔ hΓ (hq.body_typed hls hl) hst


/-! ## The rule, from right to left -/

/-- **`Quot.mk` applied to arguments with typed approximants** has the `qmk` shape at the
arguments' labels and the element's approximant among its approximants, at an informative
instance. -/
theorem mkApp_interp {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    (hq : QuotSpec) {u : VLevel} (hu : u.WF LModel.U) (hrel : (Univ.mk u).rel = true)
    {A R a : VExpr} (hargs : ArgsEq Γ (mkArgTys [u]) [A, R, a] [A, R, a]) {g : VExpr → TShape}
    (hg : ∀ b ∈ [A, R, a], Interp Δ Γ b σ ρ (g b))
    (hdom : ∀ r (hr : r < [A, R, a].length), ∃ d,
      Interp Δ (teleCtx (mkArgTys [u]) r) (teleEntry (mkArgTys [u]) r)
        (Subst.dflt.consList (([A, R, a].take r).map (·.subst σ)))
        (Valuation.ofList (([A, R, a].take r).map g)) d ∧
      d.HasType Δ .type ∧
      d.Slot Δ ((teleEntry (mkArgTys [u]) r).subst
        (Subst.dflt.consList (([A, R, a].take r).map (·.subst σ)))) ([A, R, a][r].subst σ)
        (g [A, R, a][r])) :
    ∃ K, (g a).1 ≤ K ∧ Interp Δ Γ (.appN (.const ``Quot.mk [u]) [A, R, a]) σ ρ
        (Shape.T (n := K+1) (.qmk [u] ([A, R, a].map (·.subst σ)) ((g a).2.lift K))) := by
  have hTs : ⊢ (mkArgTys [u]).reverse := hq.mkArgTele rfl hu
  have hgw : ∀ b ∈ [A, R, a], (g b).WF Δ := fun b hb => (hg b hb).wf
  have hK : ∀ b ∈ [A, R, a], (g b).1 ≤ ([A, R, a].map fun b => (g b).1).foldr max 0 :=
    fun b hb => le_foldr_max (fun b => (g b).1) hb
  generalize ([A, R, a].map fun b => (g b).1).foldr max 0 = K at hK
  have hKa := hK a (by simp)
  have hyw : ((g a).2.lift K).WF Δ := (Shape.lift_wf hKa).2 (hgw a (by simp))
  have hlab := hq.mkArgsEq (ls := [u]) rfl hu (hargs.subst hΔ W)
  have hXw : TShape.WF Δ (Shape.T (n := K+1) (.qmk [u] ([A, R, a].map (·.subst σ))
      ((g a).2.lift K))) := ⟨hlab.refl_l, hyw⟩
  have hXnb : ¬ (Shape.T (n := K+1) (.qmk [u] ([A, R, a].map (·.subst σ))
      ((g a).2.lift K))).2.IsBot := id
  generalize hX : Shape.T (n := K+1) (.qmk [u] ([A, R, a].map (·.subst σ))
      ((g a).2.lift K)) = X at hXw hXnb
  have hXl : X.1 = K + 1 := by rw [← hX]
  have hgl : ∀ b ∈ [A, R, a], (g b).WF Δ ∧ (g b).1 ≤ X.1 :=
    fun b hb => ⟨hgw b hb, hXl ▸ Nat.le_succ_of_le (hK b hb)⟩
  have hargsσ : ArgsEq Δ (mkArgTys [u]) ([] ++ ([A, R, a].map fun b => (b.subst σ, g b)).map (·.1))
      ([] ++ ([A, R, a].map fun b => (b.subst σ, g b)).map (·.1)) := by
    simpa [Function.comp_def] using hargs.subst hΔ W
  obtain ⟨hw, hcT⟩ := onePath_spec hTs _ [] [] ([A, R, a].map fun b => (b.subst σ, g b)) X rfl
    rfl rfl hΔ hargsσ
    (fun p hp => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp; exact hgl b hb) hXw hXnb
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ (Rs := mkArgTys [u]) (pre := [])
    (f := (·.subst σ)) (leaf := X) (L := [A, R, a]) rfl hgl
  have hXent : X.entries = [] := by rw [← hX]; rfl
  have hcs : CurriedI (mkOut [u] (Univ.mk u).rel) Δ [] [] (mkArgTys [u])
      (onePath (mkArgTys [u]) [] ([A, R, a].map fun b => (b.subst σ, g b)) X) := by
    refine CurriedI.of_paths hcT fun path out hf hl => ?_
    have hl' := onePath_follow_len _ _ _ _ hXent path out hf
    have hout := onePath_follow_prefix hf hl'
    rw [List.take_of_length_le (by rw [hEl, hl]; exact Nat.le_refl _)] at hout
    subst hout
    rw [onePath_leafOf _ _ _ _ rfl, hEtm, List.nil_append, List.nil_append]
    subst hX
    refine .inr ⟨hrel, K, [u], _, _, rfl, hlab.refl_l, hyw, ?_⟩
    have h1 : List.Forall₂ (TShape.LE Δ) [g a] _ := Forall₂.drop 2 hEinp
    obtain ⟨b, u', hb, hu', he⟩ := List.forall₂_cons_left_iff.1 h1
    rw [he]; cases hu'
    exact .cons ((TShape.lift_le_self hΔ hKa (hgw a (by simp))).trans hΔ hb) .nil
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r d => ∀ hr : r < [A, R, a].length,
      Interp Δ (teleCtx (mkArgTys [u]) r) (teleEntry (mkArgTys [u]) r)
        (Subst.dflt.consList (([A, R, a].take r).map (·.subst σ)))
        (Valuation.ofList (([A, R, a].take r).map g)) d ∧
      d.HasType Δ .type ∧
      d.Slot Δ ((teleEntry (mkArgTys [u]) r).subst
        (Subst.dflt.consList (([A, R, a].take r).map (·.subst σ)))) ([A, R, a][r].subst σ)
        (g [A, R, a][r]))
    3 fun r hr => by
      obtain ⟨d, hd⟩ := hdom r hr; exact ⟨d, fun _ => hd⟩
  have hstage {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (mkArgTys [u]) []
      ([A, R, a].map fun b => (b.subst σ, g b)) X).take pre.length) :
      pathStage pre = Subst.dflt.consList (([A, R, a].take pre.length).map (·.subst σ)) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathStage, List.map_take, hEtm, ← List.map_take]
  have hval {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (mkArgTys [u]) []
      ([A, R, a].map fun b => (b.subst σ, g b)) X).take pre.length) (i : Nat) :
      (Valuation.ofList (([A, R, a].take pre.length).map g) i).LE Δ (pathVal pre i) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathVal, List.map_take, List.map_take]
    exact Valuation.ofList_le (Forall₂.take' r hEinp) i
  have hconst : Interp Δ Γ (.const ``Quot.mk [u]) σ ρ
      (onePath (mkArgTys [u]) [] ([A, R, a].map fun b => (b.subst σ, g b)) X) := by
    refine .mkConst (dom := fun path => D (path.length - 1)) hq rfl hu hcs hw
      (fun path pre e hf => ?_) (fun path pre e hf => ?_) (.refl hw)
    · obtain ⟨hr, h1, -, hp⟩ := onePath_follow_snoc hXent hf
      rw [hp, Nat.add_sub_cancel, hstage h1]
      have hr' : pre.length < 3 := by rw [hEl] at hr; exact hr
      exact ((hD pre.length hr') hr').1.mono_val hΔ fun i _ _ => hval h1 i
    · obtain ⟨hr, h1, h2, hp⟩ := onePath_follow_snoc hXent hf
      rw [hp, Nat.add_sub_cancel, hstage h1]
      have hr' : pre.length < 3 := by rw [hEl] at hr; exact hr
      obtain ⟨-, hty, hsl⟩ := (hD pre.length hr') hr'
      obtain ⟨htm, k, hk, hinp⟩ := hEr pre.length hr hr'
      rw [h2, htm, hinp]
      exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans (hgl _ (List.getElem_mem _)).2 hk), hsl.2⟩
  have := onePath_interp hTs hΔ W hXw hXnb (mkArgTys [u]) [] [] [A, R, a] rfl rfl rfl
    (by simpa using hargs) (fun b hb => ⟨hg b hb, (hgl b hb).2⟩) (by simpa using hconst)
  subst hX
  exact ⟨K, hKa, by simpa using this⟩

/-- **`Quot.lift` applied to arguments with typed approximants** has a leaf among its
approximants, given its witness, its reading as `f a` and its code. -/
theorem liftApp_interp {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hlsuv : ls = [u, v])
    (hu : u.WF LModel.U) (hv : v.WF LModel.U) {es : List (VExpr × TShape)}
    (hargs : ArgsEq Γ (liftArgTys ls) (es.map (·.1)) (es.map (·.1))) {leaf : TShape}
    (hlw : leaf.WF Δ) (hlnb : ¬ leaf.2.IsBot)
    (hg : ∀ p ∈ es, Interp Δ Γ p.1 σ ρ p.2 ∧ p.2.1 ≤ leaf.1)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (liftArgTys ls) r) (teleEntry (liftArgTys ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (liftArgTys ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    {wa : VExpr}
    (hwit : ∀ xs, List.Forall₂ (fun x p => LiftOf leaf.1 x p.2) xs es →
      LiftWitness Δ u (es.map (·.1.subst σ)) xs wa)
    (hleaf : ∀ xs, List.Forall₂ (fun x p => LiftOf leaf.1 x p.2) xs es →
      Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
        (liftStage (es.map (·.1.subst σ)) wa) (Valuation.ofList (liftList xs)) leaf)
    {dc : TShape}
    (hcod : ∀ xs, List.Forall₂ (fun x p => LiftOf leaf.1 x p.2) xs es →
      Interp Δ (liftArgTys ls).reverse ((.bvar 3))
        (Subst.dflt.consList (es.map (·.1.subst σ))) (Valuation.ofList xs) dc)
    (hcs : dc.HasType Δ .type ∧ dc.Slot Δ ((VExpr.bvar 3).subst
      (Subst.dflt.consList (es.map (·.1.subst σ))))
      (VExpr.appN (.const ``Quot.lift ls) (es.map (·.1.subst σ))) leaf) :
    Interp Δ Γ (.appN (.const ``Quot.lift ls) (es.map (·.1))) σ ρ leaf := by
  have hls : ∀ l ∈ ls, l.WF LModel.U := by subst hlsuv; simp [hu, hv]
  have hTs := hq.liftArgTele hls
  have hel : es.length = (liftArgTys ls).length := by simpa using hargs.1
  have hgl : ∀ p ∈ es, p.2.WF Δ ∧ p.2.1 ≤ leaf.1 := fun p hp => ⟨(hg p hp).1.wf, (hg p hp).2⟩
  have hargsσ : ArgsEq Δ (liftArgTys ls) ([] ++ (es.map fun p => (p.1.subst σ, p.2)).map (·.1))
      ([] ++ (es.map fun p => (p.1.subst σ, p.2)).map (·.1)) := by
    simpa [Function.comp_def] using hargs.subst hΔ W
  obtain ⟨hw, hcT⟩ := onePath_spec hTs _ [] [] (es.map fun p => (p.1.subst σ, p.2)) leaf rfl
    (by rw [List.length_map]; exact hel) rfl hΔ hargsσ
    (fun p hp => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact hgl a ha) hlw hlnb
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ (Rs := liftArgTys ls) (pre := [])
    (L := es) (f := fun p => p.1.subst σ) (g := Prod.snd) (leaf := leaf) hel hgl
  have hz : (es.map fun p => (p.1.subst σ, p.2)).length = (liftArgTys ls).length := by
    rw [List.length_map]; exact hel
  have hEL : List.Forall₂ (fun x p => LiftOf leaf.1 x p.2)
      ((onePathEnts (liftArgTys ls) [] (es.map fun p => (p.1.subst σ, p.2)) leaf).map (·.inp))
      es :=
    Forall₂.map_left_iff.2 (forall₂_map_right (h := fun p : VExpr × TShape => (p.1.subst σ, p.2)) |>.1
      (onePathEnts_inp _ [] _ leaf hz))
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r a => ∀ hr : r < es.length,
      Interp Δ (teleCtx (liftArgTys ls) r) (teleEntry (liftArgTys ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (liftArgTys ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    es.length fun r hr => by
      obtain ⟨a, ha⟩ := hdom r hr; exact ⟨a, fun _ => ha⟩
  have hstage {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (liftArgTys ls) []
      (es.map fun p => (p.1.subst σ, p.2)) leaf).take pre.length) :
      pathStage pre = Subst.dflt.consList ((es.take pre.length).map (·.1.subst σ)) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathStage, List.map_take, hEtm, ← List.map_take]
  have hval {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (liftArgTys ls) []
      (es.map fun p => (p.1.subst σ, p.2)) leaf).take pre.length) (i : Nat) :
      (Valuation.ofList ((es.take pre.length).map (·.2)) i).LE Δ (pathVal pre i) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathVal, List.map_take, List.map_take]
    exact Valuation.ofList_le (Forall₂.take' r hEinp) i
  have hfull {path es'} (hf : (onePath (liftArgTys ls) []
      (es.map fun p => (p.1.subst σ, p.2)) leaf).follow path = some es')
      (hl : es'.length = (liftArgTys ls).length) :
      es' = onePathEnts (liftArgTys ls) [] (es.map fun p => (p.1.subst σ, p.2)) leaf := by
    have hp := onePath_follow_prefix hf (Nat.le_of_eq (by rw [hl, hEl, hel]))
    rwa [List.take_of_length_le (Nat.le_of_eq (by rw [hl, hEl, hel]))] at hp
  have hne : liftArgTys ls ≠ [] := by
    intro h; have := length_liftArgTys (ls := ls); rw [h] at this; cases this
  have D' : LiftData Δ ls u
      (onePath (liftArgTys ls) [] (es.map fun p => (p.1.subst σ, p.2)) leaf)
      (fun path => D (path.length - 1)) (fun _ => dc) (fun _ => wa) := by
    refine ⟨hcT, hw, fun path pre e hf hl => ?_, fun path pre e hf hl => ?_,
      fun path es' hf hl => ?_, fun path es' hf hl => ?_, fun path es' hf hl => ?_,
      fun path es' hf hl => ?_⟩
    · obtain ⟨h1, -, hp⟩ := onePath_follow_snoc' hf (by rw [hEl, hel]; exact hl)
      rw [hp, Nat.add_sub_cancel, hstage h1]
      exact ((hD pre.length (by rw [hel]; omega)) (by rw [hel]; omega)).1.mono_val hΔ
        fun i _ _ => hval h1 i
    · obtain ⟨h1, h2, hp⟩ := onePath_follow_snoc' hf (by rw [hEl, hel]; exact hl)
      rw [hp, Nat.add_sub_cancel, hstage h1]
      obtain ⟨-, hty, hsl⟩ := (hD pre.length (by rw [hel]; omega)) (by rw [hel]; omega)
      obtain ⟨htm, k, hk, hinp⟩ := hEr pre.length (by rw [hEl, hel]; exact hl)
        (by rw [hel]; exact hl)
      rw [h2, htm, hinp]
      exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans (hgl _ (List.getElem_mem _)).2 hk), hsl.2⟩
    · rw [hfull hf hl, hEtm]; exact hwit _ hEL
    · rw [hfull hf hl, hEtm, onePathEnts_last _ _ _ _ hz hne]; exact hleaf _ hEL
    · rw [hfull hf hl, pathStage, pathVal, hEtm]; exact hcod _ hEL
    · rw [hfull hf hl, pathStage, hEtm, onePathEnts_last _ _ _ _ hz hne]; exact hcs
  have hconst := D'.interp (Γ := Γ) (σ := σ) (ρ := ρ) hq hlsuv hu hv (.refl hw)
  have := onePath_interp' hTs hΔ W hlw hlnb (liftArgTys ls) [] [] es rfl hel rfl
    (by simpa using hargs) hg (by simpa using hconst)
  simpa using this



/-! ## The rule at a stage -/

theorem QuotSpec.rule_instL (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U) :
    [] ⊢ .lams (quotCtx ls) (.appN (.const ``Quot.lift ls) (liftArgs u)) ≡
      .lams (quotCtx ls) (.app (.bvar 2) (.bvar 0)) : .foralls (quotCtx ls) (.bvar 3) := by
  have h := VEnv.IsDefEq.extra (env := LModel.env) (uvars := LModel.U) (Γ := []) hq.defeq hl
    (by simp [hls, quotDefEq_eq])
  subst hls
  exact h

theorem QuotSpec.lhs_typed (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U) :
    (quotCtx ls).reverse ⊢ .appN (.const ``Quot.lift ls) (liftArgs u) : .bvar 3 :=
  hq.lift_app_typed hl (by simp [hls]) (liftArgs_eq hq hls hl)

/-- **The rule at a typed stage of its binders.** -/
theorem QuotSpec.rule_at (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U) {Δ : List VExpr} {σ : Subst} (hΔ : ⊢ Δ)
    (W : SubstEq Δ σ σ (quotCtx ls).reverse) :
    Δ ⊢ (VExpr.app (.bvar 2) (.bvar 0)).subst σ ≡
      (VExpr.appN (.const ``Quot.lift ls) (liftArgs u)).subst σ : (VExpr.bvar 3).subst σ := by
  have hext0 := hq.rule_instL hls hl
  generalize hBs : quotCtx ls = Bs at hext0 W
  have hcl := VEnv.IsDefEq.closedN henv hext0 trivial
  have hcl' := VEnv.IsDefEq.closedN henv hext0.symm trivial
  obtain ⟨_, hTy0⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial hext0
  have hclT := VEnv.IsDefEq.closedN henv hTy0 trivial
  let as := (bvars Bs.length 0).map (·.subst σ)
  let τ0 : Subst := fun i => σ (i + Bs.length)
  have hτ : τ0.consList as = σ := by
    funext i
    by_cases hi : i < Bs.length
    · rw [Subst.consList_lt _ _ _ (by simp [as]; exact hi)]
      simp [as, bvars, List.getElem_map, List.getElem_range, ← List.map_reverse, VExpr.subst]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + Bs.length := ⟨i - Bs.length, by omega⟩
      have := VExpr.Subst.consList_ge τ0 as k
      simp only [as, List.length_map, length_bvars] at this
      rw [this]
  have hlen' : as.length = Bs.length := by simp [as]
  have hTele : LModel.env.IsTele LModel.U [] Bs := by
    rw [← hBs]; exact isTele_of_onCtx (hq.quotCtxTele hls hl)
  have W' : SubstEq Δ (τ0.consList as) (τ0.consList as) (Bs.reverse ++ []) := by
    rw [hτ, List.append_nil]; exact W
  have hbody : (Bs.reverse ++ []) ⊢ .app (.bvar 2) (.bvar 0) : .bvar 3 := by
    rw [List.append_nil, ← hBs]; exact hq.body_typed hls hl
  have hlhs : (Bs.reverse ++ []) ⊢ .appN (.const ``Quot.lift ls) (liftArgs u) : .bvar 3 := by
    rw [List.append_nil, ← hBs]; exact hq.lhs_typed hls hl
  have hR := VEnv.IsDefEq.lams_beta henv hΔ (Δ := []) (τ := τ0) .nil hTele hbody hlen' W'
  have hL := VEnv.IsDefEq.lams_beta henv hΔ (Δ := []) (τ := τ0) .nil hTele hlhs hlen' W'
  rw [hcl.subst_eq Subst.Fixes.zero, hτ] at hL
  rw [hcl'.subst_eq Subst.Fixes.zero, hτ] at hR
  have hX : Δ ⊢ VExpr.lams Bs (.appN (.const ``Quot.lift ls) (liftArgs u)) ≡
      .lams Bs (.app (.bvar 2) (.bvar 0)) : (VExpr.foralls Bs (.bvar 3)).subst τ0 := by
    rw [hclT.subst_eq Subst.Fixes.zero]; exact hext0.weak0 henv
  have hA := VEnv.IsDefEq.appN_substT (Δ := []) hX hlen' W'
  rw [hτ] at hA
  exact hR.symm.trans (hA.symm.trans hL)


theorem TypedAt.bvar_sort {Γ : List VExpr} {i : Nat} {u : VLevel} (hlk : Lookup Γ i (.sort u)) :
    TypedAt Γ (.bvar i) (.sort u) := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨s, hs, hsl⟩ := hAdm.lookupCanon hlk
  exact ⟨s, hs, hsl.1.hasType.mono_l hAdm.ctx hm.bvar_le⟩

theorem TShape.HasType.type_of_sortAt {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {u : VLevel} {σ ρ}
    {m a : TShape} (ha : Interp Δ Γ (.sort u) σ ρ a) (h : m.HasType Δ a) : m.HasType Δ .type :=
  (h.mono_r hΔ _ ha.le_sort (.sort rfl)).cumul rfl (Bool.le_true _)

theorem qmkVal_lift {k j : Nat} {ls : List VLevel} {as : List VExpr} {y : Shape k}
    (_h : k + 1 ≤ j + 1) :
    qmkVal ((Shape.T (n := k+1) (.qmk ls as y)).lift (j + 1)) = (y.lift j).T := rfl

/-- **Below `f a` is `Quot.lift` applied to the rule's arguments.** -/
theorem quot_from (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U)
    (hty : SoundTy (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0)) (.bvar 3))
    (hBty : ∀ {i A}, Lookup (quotCtx ls).reverse i A → TypedAt (quotCtx ls).reverse A .type)
    {Δ σ ρ} (hAdm : Adm Δ (quotCtx ls).reverse σ ρ) {m : TShape}
    (h : Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0)) σ ρ m) :
    Interp Δ (quotCtx ls).reverse (.appN (.const ``Quot.lift ls) (liftArgs u)) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  have hΓ := hq.quotCtxTele hls hl
  have hu : u.WF LModel.U := hl u (by simp [hls])
  have hv : v.WF LModel.U := hl v (by simp [hls])
  obtain ⟨m', dc, hm', hle, hdc, hsl⟩ := hty hAdm h
  by_cases hb : m'.2.IsBot
  · exact Interp.of_bot (TShape.le_bot hΔ (hm'.wf.eq_bot_of_isBot hb) hle)
  have l0 : Lookup (quotCtx ls).reverse 0 (.bvar 5) := by
    rw [quotCtx_eq, List.reverse_append]; exact lookup_zero' rfl
  have l3 : Lookup (quotCtx ls).reverse 3 (.sort v) := by
    subst hls
    exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl
  have l5 : Lookup (quotCtx ls).reverse 5 (.sort u) := by
    subst hls
    exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ'
      (lookup_zero' rfl) rfl) rfl) rfl) rfl) rfl
  have hlk : ∀ i, i < 6 → ∃ A, Lookup (quotCtx ls).reverse i A := fun i hi =>
    exists_lookup (show i < (quotCtx ls).reverse.length from hi)
  have hvar : ∀ i, i < 6 → Interp Δ (quotCtx ls).reverse (.bvar i) σ ρ (ρ i) := fun i hi =>
    let ⟨_, h⟩ := hlk i hi; .bvar h (.refl (hwρ h))
  -- the quotient type's atom at the stage
  have hmk := mkArgs_eq hq hls hl
  have hlabQ : QuotLabelEq Δ [u] [σ 5, σ 4] [u] [σ 5, σ 4] := by
    have hq2 : ArgsEq (quotCtx ls).reverse (quotArgTys [u]) [.bvar 5, .bvar 4]
        [.bvar 5, .bvar 4] := hmk.init
    exact hq.quotArgsEq rfl hu (hq2.subst hΔ W)
  have hwa := TShape.WF.quotAtom hlabQ
  have hαt : (TShape.quotAtom [u] [σ 5, σ 4]).HasType Δ .type :=
    .quot hwa fun _ _ => Bool.le_true _
  -- the major premise's input
  let g : VExpr → TShape := fun e => match e with | .bvar i => ρ i | _ => TShape.bot
  obtain ⟨X, hXI, hXty, hXw, hXwit, hX0⟩ : ∃ X : TShape, Interp Δ (quotCtx ls).reverse
      (mkApp u) σ ρ X ∧ X.HasType Δ (TShape.quotAtom [u] [σ 5, σ 4]) ∧ (∀ o, X.WF Δ o) ∧
      (∀ k (xs : List TShape), X.1 ≤ k → xs[5]? = some (X.lift k) →
        LiftWitness Δ u ((liftArgs u).map (·.subst σ)) xs (σ 0)) ∧
      (∀ k, X.1 ≤ k → (ρ 0).LE Δ (qmkVal (X.lift k))) := by
    cases hr : (Univ.mk u).rel with
    | false =>
      have hu0 : u ≈ .zero := VLevel.isZero_iff.1 (by simpa using hr)
      have hρ0 := Adm.slot_bot_of_prop hAdm l0 (TypedAt.bvar_sort l5) hu0
      refine ⟨TShape.bot, .bot, .bot hαt, fun _ => TShape.WF.bot (n := 0), fun k xs _ _ => ?_,
        fun k _ => TShape.bot_le' hρ0⟩
      exact .inr ⟨hr, σ 5, rfl, W.lookup l0⟩
    | true =>
      have hdomM : ∀ r (hr : r < [VExpr.bvar 5, .bvar 4, .bvar 0].length), ∃ d,
          Interp Δ (teleCtx (mkArgTys [u]) r) (teleEntry (mkArgTys [u]) r)
            (Subst.dflt.consList (([VExpr.bvar 5, .bvar 4, .bvar 0].take r).map (·.subst σ)))
            (Valuation.ofList (([VExpr.bvar 5, .bvar 4, .bvar 0].take r).map g)) d ∧
          d.HasType Δ .type ∧
          d.Slot Δ ((teleEntry (mkArgTys [u]) r).subst
            (Subst.dflt.consList (([VExpr.bvar 5, .bvar 4, .bvar 0].take r).map (·.subst σ))))
            ([VExpr.bvar 5, .bvar 4, .bvar 0][r].subst σ) (g [VExpr.bvar 5, .bvar 4, .bvar 0][r]) := by
        intro r hr
        have hTs := hq.mkArgTele (ls := [u]) rfl hu
        match r, hr with
        | 0, _ =>
          exact dom_of_lift hAdm hTs (r := 0) (L := [.bvar 5, .bvar 4, .bvar 0]) rfl
            (by rw [length_mkArgTys]; decide)
            (l := .skip (.skip (.skip (.skip (.skip .refl)))))
            (by subst hls; exact .skip (.skip (.skip (.skip (.skip .refl)))))
            (fun i hi => by obtain rfl : i = 0 := by omega
                            rfl) hBty (g := g) (fun _ => rfl)
        | 1, _ =>
          exact dom_of_lift hAdm hTs (r := 1) (L := [.bvar 5, .bvar 4, .bvar 0]) rfl
            (by rw [length_mkArgTys]; decide)
            (l := .skip (.skip (.skip (.skip .refl))))
            (by subst hls; exact .skip (.skip (.skip (.skip .refl))))
            (fun i hi => by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                            all_goals rfl) hBty (g := g) (fun _ => rfl)
        | 2, _ =>
          exact dom_of_lift hAdm hTs (r := 2) (L := [.bvar 5, .bvar 4, .bvar 0]) rfl
            (by rw [length_mkArgTys]; decide)
            (l := .cons (.skip (.skip (.skip .refl))))
            (by subst hls; exact .cons (.skip (.skip (.skip .refl))))
            (fun i hi => by obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                            all_goals rfl) hBty (g := g) (fun _ => rfl)
      have hgM : ∀ b ∈ [VExpr.bvar 5, .bvar 4, .bvar 0], Interp Δ (quotCtx ls).reverse b σ ρ (g b) := by
        intro b hb
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact hvar 5 (by decide)
        · exact hvar 4 (by decide)
        · exact hvar 0 (by decide)
      obtain ⟨K, hK, hI⟩ := mkApp_interp hΔ W hq hu hr hmk hgM hdomM
      have hXw := hI.wf
      refine ⟨_, hI, .qmk hXw hwa fun u' h => by cases h; exact hr, fun _ => hXw,
        fun k xs hk hx => ?_, fun k hk => ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
        exact .inl ⟨hr, k', [u], _, _, hx, hq.mkArgsEq rfl hu (hmk.subst hΔ W)⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
        have hw0 := hwρ l0
        have hKk : K ≤ k' := by simp at hk; omega
        exact (TShape.self_le_lift hΔ hK hw0).trans hΔ
          (TShape.self_le_lift hΔ hKk ((Shape.lift_wf hK).2 hw0))
  -- the one-path shape's level
  let L := max m'.1 (max X.1 (max (ρ 5).1 (max (ρ 4).1 (max (ρ 3).1 (max (ρ 2).1 (ρ 1).1)))))
  have hLm : m'.1 ≤ L := Nat.le_max_left ..
  have hLX : X.1 ≤ L := by simp only [L]; omega
  have hLρ : ∀ i, 1 ≤ i → i ≤ 5 → (ρ i).1 ≤ L := by
    intro i h1 h5; simp only [L]
    obtain rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    all_goals omega
  let es : List (VExpr × TShape) :=
    [(.bvar 5, ρ 5), (.bvar 4, ρ 4), (.bvar 3, ρ 3), (.bvar 2, ρ 2), (.bvar 1, ρ 1), (mkApp u, X)]
  have hesL : es.map (·.1) = liftArgs u := rfl
  have hleafW : (m'.lift L).WF Δ := (Shape.lift_wf hLm).2 hm'.wf
  have hleafNB : ¬ (m'.lift L).2.IsBot := fun h' => hb ((Shape.lift_isBot hLm).1 h')
  have hg : ∀ p ∈ es, Interp Δ (quotCtx ls).reverse p.1 σ ρ p.2 ∧ p.2.1 ≤ (m'.lift L).1 := by
    intro p hp
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hvar 5 (by decide), hLρ 5 (by decide) (by decide)⟩
    · exact ⟨hvar 4 (by decide), hLρ 4 (by decide) (by decide)⟩
    · exact ⟨hvar 3 (by decide), hLρ 3 (by decide) (by decide)⟩
    · exact ⟨hvar 2 (by decide), hLρ 2 (by decide) (by decide)⟩
    · exact ⟨hvar 1 (by decide), hLρ 1 (by decide) (by decide)⟩
    · exact ⟨hXI, hLX⟩
  have hTs := hq.liftArgTele hl
  let g' : VExpr → TShape := fun e => match e with | .bvar i => ρ i | _ => X
  have hdomL : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (liftArgTys ls) r) (teleEntry (liftArgTys ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (liftArgTys ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2 := by
    intro r hr
    match r, hr with
    | 0, _ =>
      exact dom_of_lift hAdm hTs (r := 0) (L := liftArgs u) rfl (by rw [length_liftArgTys]; decide)
        (l := .skip (.skip (.skip (.skip (.skip .refl)))))
        (by subst hls; exact .skip (.skip (.skip (.skip (.skip .refl)))))
        (fun i hi => by obtain rfl : i = 0 := by omega
                        rfl) hBty (g := g') (fun _ => rfl)
    | 1, _ =>
      exact dom_of_lift hAdm hTs (r := 1) (L := liftArgs u) rfl (by rw [length_liftArgTys]; decide)
        (l := .skip (.skip (.skip (.skip .refl))))
        (by subst hls; exact .skip (.skip (.skip (.skip .refl))))
        (fun i hi => by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                        all_goals rfl) hBty (g := g') (fun _ => rfl)
    | 2, _ =>
      exact dom_of_lift hAdm hTs (r := 2) (L := liftArgs u) rfl (by rw [length_liftArgTys]; decide)
        (l := .skip (.skip (.skip .refl)))
        (by subst hls; exact .skip (.skip (.skip .refl)))
        (fun i hi => by obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                        all_goals rfl) hBty (g := g') (fun _ => rfl)
    | 3, _ =>
      exact dom_of_lift hAdm hTs (r := 3) (L := liftArgs u) rfl (by rw [length_liftArgTys]; decide)
        (l := .skip (.skip .refl))
        (by subst hls; exact .skip (.skip .refl))
        (fun i hi => by obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                        all_goals rfl) hBty (g := g') (fun _ => rfl)
    | 4, _ =>
      exact dom_of_lift hAdm hTs (r := 4) (L := liftArgs u) rfl (by rw [length_liftArgTys]; decide)
        (l := .skip .refl)
        (by subst hls; exact .skip .refl)
        (fun i hi => by
          obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          all_goals rfl) hBty (g := g') (fun _ => rfl)
    | 5, _ =>
      have hσ5 := (liftArgs_eq hq hls hl).subst hΔ W
      have h5 : ArgsEq Δ ((liftArgTys ls).take 5) [σ 5, σ 4, σ 3, σ 2, σ 1]
          [σ 5, σ 4, σ 3, σ 2, σ 1] := by
        have e : liftArgTys ls = (liftArgTys ls).take 5 ++ (liftArgTys ls).drop 5 :=
          (List.take_append_drop ..).symm
        have := (e ▸ hσ5).takeLen
        simpa [liftTy0, quotTy0] using this
      have hall : ArgsEq (teleCtx (liftArgTys ls) 5) (quotArgTys [u]) [.bvar 4, .bvar 3]
          [.bvar 4, .bvar 3] := by
        obtain ⟨⟨-, _, hS⟩, _, hR⟩ := hq.quotArgTele (ls := [u]) rfl hu
        subst hls
        refine ⟨rfl, rfl, .cons (.cons .nil hS (.bvar ?_)) hR (.bvar ?_)⟩
        · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl)
            rfl) rfl
        · exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl
      have hI5 := quotAtom_interp_at hq (ls := [u]) rfl hu hΔ (Γ := teleCtx (liftArgTys ls) 5)
        (σ := Subst.dflt.consList [σ 5, σ 4, σ 3, σ 2, σ 1])
        (ρ := Valuation.ofList [ρ 5, ρ 4, ρ 3, ρ 2, ρ 1]) (args := [.bvar 4, .bvar 3]) h5.2.2 rfl hall
      have e5 : teleEntry (liftArgTys ls) 5 = .appN (.const ``Quot [u]) [.bvar 4, .bvar 3] := by
        subst hls; rfl
      refine ⟨_, ?_, hαt, ⟨.base id hXty (hXw _), ?_⟩⟩
      · rw [e5]; exact hI5
      · rw [e5]
        exact ⟨hlabQ, [u], [σ 5, σ 4], hlabQ, .inl rfl⟩
  -- the inputs a path is fed with
  have hxs6 {xs : List TShape} (hxs : List.Forall₂ (fun x p => LiftOf (m'.lift L).1 x p.2) xs es) :
      ∃ x0 x1 x2 x3 x4 k, xs = [x0, x1, x2, x3, x4, X.lift k] ∧ L ≤ k ∧
        LiftOf L x0 (ρ 5) ∧ LiftOf L x1 (ρ 4) ∧ LiftOf L x2 (ρ 3) ∧ LiftOf L x3 (ρ 2) ∧
        LiftOf L x4 (ρ 1) := by
    obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ :=
      list_six ((Lean4Lean.List.Forall₂.length_eq hxs).trans rfl)
    simp only [es, List.forall₂_cons] at hxs
    obtain ⟨h0, h1, h2, h3, h4, ⟨k, hk, rfl⟩, -⟩ := hxs
    exact ⟨x0, x1, x2, x3, x4, k, rfl, hk, h0, h1, h2, h3, h4⟩
  have hlift := liftApp_interp hΔ W hq hls hu hv (es := es)
    (by rw [hesL]; exact liftArgs_eq hq hls hl) hleafW hleafNB hg hdomL (wa := σ 0)
    (fun xs hxs => by
      obtain ⟨x0, x1, x2, x3, x4, k, rfl, hk, -⟩ := hxs6 hxs
      exact hXwit k _ (Nat.le_trans hLX hk) rfl)
    (fun xs hxs => by
      obtain ⟨x0, x1, x2, x3, x4, k, rfl, hk, h0, h1, h2, h3, h4⟩ := hxs6 hxs
      have hst := (liftStage_self hΔ hq hls hl W (W.lookup l0)).symm hΔ
      have hV : ρ.LE Δ (quotCtx ls).reverse
          (Valuation.ofList (liftList [x0, x1, x2, x3, x4, X.lift k])) := by
        intro i A hl'
        have hi := hl'.lt
        change i < 6 at hi
        match i, hi with
        | 0, _ => exact hX0 k (Nat.le_trans hLX hk)
        | 1, _ => exact h4.le hΔ (hwρ hl') (hLρ 1 (by decide) (by decide))
        | 2, _ => exact h3.le hΔ (hwρ hl') (hLρ 2 (by decide) (by decide))
        | 3, _ => exact h2.le hΔ (hwρ hl') (hLρ 3 (by decide) (by decide))
        | 4, _ => exact h1.le hΔ (hwρ hl') (hLρ 4 (by decide) (by decide))
        | 5, _ => exact h0.le hΔ (hwρ hl') (hLρ 5 (by decide) (by decide))
      exact ((Interp.lift hΔ hLm hm').mono_val hΔ hV).stage hΔ hΓ (hq.body_typed hls hl) hst)
    (dc := dc)
    (fun xs hxs => by
      obtain ⟨x0, x1, x2, x3, x4, k, rfl, hk, h0, h1, h2, h3, h4⟩ := hxs6 hxs
      exact .bvar (beta_lookup hls)
        (hdc.bvar_le.trans hΔ (h2.le hΔ (hwρ l3) (hLρ 3 (by decide) (by decide)))))
    (by
      obtain ⟨a, ha, hca⟩ := TypedAt.bvar_sort l3 hAdm hdc
      refine ⟨hca.type_of_sortAt hΔ ha, ?_⟩
      have hd := (hsl.defeq hΔ (hq.rule_at hls hl hΔ W))
      rw [subst_appN] at hd
      exact ⟨hd.1.lift_subject hΔ hLm, hd.2⟩)
  rw [hesL] at hlift
  exact hlift.mono hΔ (hle.trans hΔ (TShape.LE.le_lift hΔ hLm hm'.wf))

/-! ## The rule -/

theorem quotDefEq_instL {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v]) :
    quotDefEq.lhs.instL ls = .lams (quotCtx ls) (.appN (.const ``Quot.lift ls) (liftArgs u)) ∧
    quotDefEq.rhs.instL ls = .lams (quotCtx ls) (.app (.bvar 2) (.bvar 0)) ∧
    quotDefEq.type.instL ls = .foralls (quotCtx ls) (.bvar 3) := by
  subst hls; exact ⟨rfl, rfl, rfl⟩

/-- **The quotient's rule is sound**, given the closed rule's pinning and its right side's
semantic typing. -/
theorem quot_soundEq (hq : QuotSpec) {ls : List VLevel} (hl : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = quotDefEq.uvars)
    (hpL : (quotDefEq.lhs.instL ls).Pinned []) (hpR : (quotDefEq.rhs.instL ls).Pinned [])
    (htyR : SoundTy [] (quotDefEq.rhs.instL ls) (quotDefEq.type.instL ls)) :
    SoundEq [] (quotDefEq.lhs.instL ls) (quotDefEq.rhs.instL ls) := by
  obtain ⟨u, v, hls⟩ : ∃ u v, ls = [u, v] := by
    match ls, hlen with | [u, v], _ => exact ⟨u, v, rfl⟩
  obtain ⟨eL, eR, eT⟩ := quotDefEq_instL hls
  rw [eL] at hpL; rw [eR] at hpR; rw [eL, eR]
  rw [eR, eT] at htyR
  have hctx := hq.quotCtxTele hls hl
  have hctx' : ⊢ ((quotCtx ls).reverse ++ []) := by simpa using hctx
  have hbody := hq.body_typed hls hl
  have hT : (quotCtx ls).reverse ⊢ .bvar 3 : .sort v := by
    have l3 : Lookup (quotCtx ls).reverse 3 (.sort v) := by
      subst hls
      exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl
    exact .bvar l3
  have hty := SoundTy.lams_inv _ hctx' (by simpa using hbody) (by simpa using hT) hpR htyR
  rw [List.append_nil] at hty
  have hBty := CtxTypedAt.lams _ hctx' (fun _ _ h => nomatch h) hpR
  rw [List.append_nil] at hBty
  refine sound_lams_eq _ hctx' hpL fun Δ σ ρ hAdm m => ?_
  rw [List.append_nil] at hAdm ⊢
  exact ⟨quot_to hq hls hl hAdm, quot_from hq hls hl hty (hBty _ _) hAdm⟩

end Lean4Lean.Labelled
