import Lean4Lean.Theory.Typing.Labelled.IndConst

/-! # Equivalent levels

The interpretation of a typed term does not see which of two equivalent level lists it is read
at (`Interp.relevel`): a sort carries its level up to `≈`, a type former and a constructor compare
their levels up to `≈`, and a constant in the unfolding table is read at the levels its body's
`body_levels` relates. A constructor's per-node witnesses are approximants of its telescope at
its levels, so this is what moving its constant between equivalent levels needs. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

theorem closedN_of_typed {Γ : List VExpr} (hΓ : ⊢ Γ) {e T : VExpr} (h : Γ ⊢ e : T) :
    e.ClosedN Γ.length :=
  VEnv.IsDefEq.closedN henv h (VEnv.CtxWF.closed henv hΓ)

theorem closedN_appN' {k : Nat} : ∀ {f : VExpr} {as : List VExpr}, f.ClosedN k →
    (∀ a ∈ as, a.ClosedN k) → (VExpr.appN f as).ClosedN k
  | _, [], hf, _ => hf
  | _, a :: as, hf, ha =>
    closedN_appN' (f := .app _ a) (as := as) ⟨hf, ha a (.head _)⟩ fun b hb => ha b (.tail _ hb)


/-- A query term moves to one at equivalent levels. -/
theorem Stable.relevel {Δ Γ : List VExpr} {σ : Subst} {a a' A T : VExpr} (hΓ : ⊢ Γ)
    (ha : Γ ⊢ a : T) (he : VEnv.EqUpToLevels LModel.U a a') (H : Stable Δ Γ σ a A) :
    Stable Δ Γ σ a' A := by
  intro Θ τ σ₂ hΘ V W
  have hc := closedN_of_typed hΓ ha
  have h := H hΘ V W
  have e1 := W.eqUpToLevels hΘ he hc
  have e2 := W.symm hΘ |>.eqUpToLevels hΘ he hc
  have h1 := (VEnv.IsDefEq.eqUpToLevels henv hΘ h e2).symm
  exact (VEnv.IsDefEq.eqUpToLevels henv hΘ h1 e1).symm

/-- The labels along a path through a curried shape are typed along its telescope. -/
theorem CurriedI.follow_argsEq {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Ts : List VExpr} (hTs : ⊢ Ts.reverse)
    (hleaf : ∀ {Δ p xs m}, out Δ p xs m → m.entries = []) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {path : List Nat} (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {p xs} {m : TShape},
      ArgsEq Δ Q p p → m.WF Δ → CurriedI out Δ p xs Rs m → ∀ {es}, m.follow path = some es →
      ArgsEq Δ (Q ++ Rs.take es.length) (p ++ es.map (·.tm)) (p ++ es.map (·.tm))
  | [], _, _, _, _, _, _, hp, _, _, es, h => by cases h; simpa using hp
  | i :: is, Rs, Q, hQ, p, xs, m, hp, hw, hc, es, h => by
    cases he : m.entries[i]? with
    | none => simp [TShape.follow, he] at h
    | some e =>
      simp only [TShape.follow, he] at h
      obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.1 h
      have hmem := List.mem_of_getElem? he
      cases Rs with
      | nil => rw [hleaf hc] at hmem; cases hmem
      | cons R Rs =>
        rcases hc with hb | ⟨n, A, g, rfl, hA, hg⟩
        · obtain ⟨k, x⟩ := m
          have : x = .bot := hb; subst this
          cases k <;> cases hmem
        simp only [TShape.entries, Shape.graph, List.mem_map] at hmem
        obtain ⟨e₀, he₀, rfl⟩ := hmem
        have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e₀ he₀
        obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
        have := follow_argsEq hTs hleaf hΔ (path := is) Rs (Q ++ [R]) (by simp [← hQ])
          (hp.snoc hR (hA.defeqDF htm)) (m := e₀.out.T) hout (hg e₀ he₀) h'
        simpa using this

theorem ctorOut_entries {cn : Name} {ls : List VLevel} {np : Nat} {rel : Bool} {Δ p xs}
    {m : TShape} (h : ctorOut cn ls np rel Δ p xs m) : m.entries = [] := by
  rcases h with hb | ⟨_, k, ls', ps, fl, fv, rfl, _⟩
  · obtain ⟨k, x⟩ := m
    have : x = .bot := hb; subst this
    cases k <;> rfl
  · rfl

/-- **A curried constructor shape at equivalent levels.** -/
theorem CurriedI.relevel_ctor {cn : Name} {d t T c} (hc : CtorSpec cn d t T c)
    {ls ls' : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (hlen : ls.length = d.uvars) (heq : List.Forall₂ (· ≈ ·) ls ls') (rel : Bool) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = d.params ++ c.fields.map (·.type) →
      ∀ {Δ p xs} {m : TShape}, ⊢ Δ → ArgsEq Δ (Q.map (·.instL ls)) p p → m.WF Δ →
      CurriedI (ctorOut cn ls d.params.length rel) Δ p xs (Rs.map (·.instL ls)) m →
      CurriedI (ctorOut cn ls' d.params.length rel) Δ p xs (Rs.map (·.instL ls')) m
  | [], Q, hQ, Δ, p, xs, m, hΔ, hp, _, h => by
    simp only [List.append_nil] at hQ; subst hQ
    rcases h with hb | ⟨hr, k, lsm, ps, fl, fv, rfl, hl, hw, hf⟩
    · exact .inl hb
    refine .inr ⟨hr, k, lsm, ps, fl, fv, rfl, hl.trans hΔ ?_, hw, hf⟩
    have h1 := hp.1; have h2 := hp.2.1
    simp only [List.length_map, List.length_append] at h1 h2
    refine ⟨rfl, heq, d, t, T, c, hc, hls, hls', hlen, ?_, ?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · rw [List.take_append_drop]
      have := hp.2.2
      rwa [ctorTele, ctorArgTys]
  | R :: Rs, Q, hQ, Δ, p, xs, m, hΔ, hp, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    have h0 := hc.1.tele
    rw [← hQ] at h0
    obtain ⟨u, hR⟩ := tele_entry' h0
    have hQ0 : OnCtx Q.reverse (LModel.env.IsType d.uvars) :=
      (onCtx_append_right (A := Rs.reverse)
        (by simpa using h0 : OnCtx (Rs.reverse ++ R :: Q.reverse) _)).1
    have hRR := (hR.instL_r henv hQ0 hls hls' heq).Lsubst hΔ
      (by have := hp.2.2; rwa [← List.map_reverse] at this)
    refine .inr ⟨n, A, g, rfl, hA.trans (.step hRR), fun e he => ?_⟩
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    have hR' : (Q.map (·.instL ls)).reverse ⊢ R.instL ls : .sort (u.inst ls) := by
      have := hR.instL hls; rwa [List.map_reverse] at this
    have hp' : ArgsEq Δ ((Q ++ [R]).map (·.instL ls)) (p ++ [e.tm]) (p ++ [e.tm]) := by
      rw [List.map_append, List.map_singleton]; exact hp.snoc hR' (hA.defeqDF htm)
    exact CurriedI.relevel_ctor hc hls hls' hlen heq rel Rs (Q ++ [R]) (by simp [← hQ]) hΔ hp'
      (m := e.out.T) hout (hg e he)

/-- A context at levels `ls` and the same at equivalent levels are definitionally equal. -/
theorem SubstEq.id_relevel {U' : Nat} {ls ls' : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hls' : ∀ l ∈ ls', l.WF LModel.U) (heq : List.Forall₂ (· ≈ ·) ls ls') :
    ∀ {Ξ : List VExpr}, OnCtx Ξ (LModel.env.IsType U') →
      SubstEq (Ξ.map (·.instL ls')) .id .id (Ξ.map (·.instL ls))
  | [], _ => .nil
  | A :: Ξ, ⟨hΞ, w, hA⟩ => by
    have W := id_relevel hls hls' heq hΞ
    have hA' : Ξ.map (·.instL ls) ⊢ A.instL ls : .sort (w.inst ls) := hA.instL hls
    have hAA : Ξ.map (·.instL ls') ⊢ (A.instL ls).subst .id ≡ A.instL ls' : .sort (w.inst ls) := by
      rw [subst_id]; exact (hA.instL_r henv hΞ hls hls' heq).ctx_id (hΞ.instL hls') W
    have := W.lift_at hA' hAA
    simpa using this

theorem ArgsEq.init {Δ Q p q : List VExpr} {R a b : VExpr}
    (h : ArgsEq Δ (Q ++ [R]) (p ++ [a]) (q ++ [b])) : ArgsEq Δ Q p q := by
  obtain ⟨h1, h2, W⟩ := h
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rw [Subst.consList_concat, Subst.consList_concat, List.reverse_append] at W
  cases W with | cons W' _ _ => exact W'

theorem Lookup.cons_transport' {Γ Γ' : List VExpr} {A A' : VExpr}
    (hL : ∀ {{i B}}, Lookup Γ i B → ∃ B', Lookup Γ' i B') :
    ∀ {{i B}}, Lookup (A :: Γ) i B → ∃ B', Lookup (A' :: Γ') i B'
  | _, _, .zero => ⟨_, .zero⟩
  | _, _, .succ h => match hL h with | ⟨_, h'⟩ => ⟨_, .succ h'⟩

theorem Lookup.exists_of_lt : ∀ {Γ : List VExpr} {i : Nat}, i < Γ.length → ∃ A, Lookup Γ i A
  | _ :: _, 0, _ => ⟨_, .zero⟩
  | _ :: _, i+1, h => let ⟨_, h'⟩ := exists_of_lt (i := i) (by simpa using h); ⟨_, .succ h'⟩

/-- The arguments of a substitution along a telescope are typed. -/
theorem ArgsEq.typed {Δ Q p p' : List VExpr} (h : ArgsEq Δ Q p p') :
    ∀ a ∈ p, ∃ A, Δ ⊢ a : A := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hi : p.length - 1 - j < Q.reverse.length := by simp [h.1.symm]; omega
  obtain ⟨A, hlk⟩ := Lookup.exists_of_lt hi
  have H := h.2.2.lookup hlk
  rw [Subst.consList_lt _ _ _ (by omega), List.getElem_reverse] at H
  have e : p.length - 1 - (p.length - 1 - j) = j := by omega
  simp only [e] at H
  exact ⟨_, H.hasType.1⟩

theorem teleCtx_map {Q : List VExpr} {ls : List VLevel} {k : Nat} :
    teleCtx (Q.map (·.instL ls)) k = ((Q.take k).reverse).map (·.instL ls) := by
  simp [teleCtx, List.map_take, List.map_reverse]

theorem teleEntry_map {Q : List VExpr} {ls : List VLevel} {k : Nat} (hk : k < Q.length) :
    teleEntry (Q.map (·.instL ls)) k = (Q[k]).instL ls := by
  simp [teleEntry, List.getElem?_map, List.getElem?_eq_getElem hk]

theorem teleCtx_ctor {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {k : Nat} :
    teleCtx (ctorArgTys d c ls) k =
      (((d.params ++ c.fields.map (·.type)).take k).reverse).map (·.instL ls) := teleCtx_map

theorem teleEntry_ctor {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {k : Nat}
    (hk : k < (d.params ++ c.fields.map (·.type)).length) :
    teleEntry (ctorArgTys d c ls) k = ((d.params ++ c.fields.map (·.type))[k]).instL ls :=
  teleEntry_map hk

/-- **A curried shape with nothing asked of its leaves, at equivalent levels.** -/
theorem CurriedI.relevel_true {U' : Nat} {Ts₀ : List VExpr}
    (h0 : OnCtx Ts₀.reverse (LModel.env.IsType U')) {ls ls' : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts₀ →
      ∀ {Δ p xs} {m : TShape}, ⊢ Δ → ArgsEq Δ (Q.map (·.instL ls)) p p → m.WF Δ →
      CurriedI (fun _ _ _ _ => True) Δ p xs (Rs.map (·.instL ls)) m →
      CurriedI (fun _ _ _ _ => True) Δ p xs (Rs.map (·.instL ls')) m
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | R :: Rs, Q, hQ, Δ, p, xs, m, hΔ, hp, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    have h0' := h0
    rw [← hQ] at h0'
    obtain ⟨u, hR⟩ := tele_entry' h0'
    have hQ0 : OnCtx Q.reverse (LModel.env.IsType U') :=
      (onCtx_append_right (A := Rs.reverse)
        (by simpa using h0' : OnCtx (Rs.reverse ++ R :: Q.reverse) _)).1
    have hRR := (hR.instL_r henv hQ0 hls hls' heq).Lsubst hΔ
      (by have := hp.2.2; rwa [← List.map_reverse] at this)
    refine .inr ⟨n, A, g, rfl, hA.trans (.step hRR), fun e he => ?_⟩
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    have hR' : (Q.map (·.instL ls)).reverse ⊢ R.instL ls : .sort (u.inst ls) := by
      have := hR.instL hls; rwa [List.map_reverse] at this
    have hp' : ArgsEq Δ ((Q ++ [R]).map (·.instL ls)) (p ++ [e.tm]) (p ++ [e.tm]) := by
      rw [List.map_append, List.map_singleton]; exact hp.snoc hR' (hA.defeqDF htm)
    exact CurriedI.relevel_true h0 hls hls' heq Rs (Q ++ [R]) (by simp [← hQ]) hΔ hp'
      (m := e.out.T) hout (hg e he)

theorem recType_eq {d : VInductDecl} {j : Nat} {Tj : VInductiveType} :
    d.recType d.recLevels d.motiveLevel j Tj = .foralls (recArgTys0 d j Tj) (recCod d j Tj) := by
  simp only [VInductDecl.recType, recArgTys0, recCod, VExpr.foralls_append]; rfl

theorem recCod_instL {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel} :
    (recCod d j Tj).instL ls = recCod d j Tj := by
  simp [recCod, VExpr.instL, instL_appN, instL_bvars]

theorem RecSpecG.const_typed {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) :
    [] ⊢ .const rn ls : .foralls (recArgTys d j Tj ls) (recCod d j Tj) := by
  have h : [] ⊢ .const rn ls : (d.recType d.recLevels d.motiveLevel j Tj).instL ls :=
    .constDF hr.const hls hls hlen (forall₂_equiv_refl ls)
  rwa [recType_eq, instL_foralls, recCod_instL] at h

theorem RecSpec.const_typed {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) :
    [] ⊢ .const rn ls : .foralls (recArgTys d j Tj ls) (recCod d j Tj) :=
  RecSpecG.const_typed (.inl hr) hls hlen

/-- A recursor applied to arguments typed along its telescope has the conclusion at them. -/
theorem RecSpecG.app_typed {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) {Δ ts : List VExpr}
    (hts : ArgsEq Δ (recArgTys d j Tj ls) ts ts) :
    Δ ⊢ .appN (.const rn ls) ts : (recCod d j Tj).subst (Subst.dflt.consList ts) := by
  have h0 := hr.const_typed hls hlen
  have h1 : Δ ⊢ .const rn ls : (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).subst
      Subst.dflt := by rw [VExpr.closed_subst henv h0]; exact h0.weak0 henv
  exact VEnv.HasType.appN_substT (Δ := []) h1 hts.1 (by simpa using hts.2.2)

theorem RecSpec.app_typed {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) {Δ ts : List VExpr}
    (hts : ArgsEq Δ (recArgTys d j Tj ls) ts ts) :
    Δ ⊢ .appN (.const rn ls) ts : (recCod d j Tj).subst (Subst.dflt.consList ts) :=
  RecSpecG.app_typed (.inl hr) hls hlen hts


theorem levelWF_appN {U : Nat} : ∀ {f : VExpr} {as : List VExpr},
    (f.appN as).LevelWF U → f.LevelWF U ∧ ∀ a ∈ as, a.LevelWF U
  | _, [], h => ⟨h, by simp⟩
  | f, a :: as, h => by
    obtain ⟨⟨hf, ha⟩, has⟩ := levelWF_appN (f := f.app a) (as := as) h
    refine ⟨hf, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact has b hb

theorem eqUpToLevels_appN {U : Nat} : ∀ {f f' : VExpr} {as : List VExpr},
    VEnv.EqUpToLevels U f f' → (∀ a ∈ as, a.LevelWF U) →
      VEnv.EqUpToLevels U (f.appN as) (f'.appN as)
  | _, _, [], h, _ => h
  | _, _, a :: as, h, ha =>
    eqUpToLevels_appN (f := .app _ a) (as := as) (.app h (.of_levelWF (ha a (.head _))))
      fun b hb => ha b (.tail _ hb)

theorem CtorLabelEq.relevel_r {Δ : List VExpr} {cn cn' : Name} {ls₀ ls ls' : List VLevel}
    {ps₀ fs₀ ps fs : List VExpr} (h : CtorLabelEq Δ cn ls₀ ps₀ fs₀ cn' ls ps fs)
    (hls' : ∀ l ∈ ls', l.WF LModel.U) (heq : List.Forall₂ (· ≈ ·) ls ls') :
    CtorLabelEq Δ cn ls₀ ps₀ fs₀ cn' ls' ps fs := by
  obtain ⟨h1, hl, d, t, T, c, hc, hls₀, _, hlen, h5, h6, h7, h8, W⟩ := h
  exact ⟨h1, forall₂_equiv_trans hl heq, d, t, T, c, hc, hls₀, hls', hlen, h5, h6, h7, h8, W⟩

/-- The head's constructor labels at equivalent levels. -/
theorem headLvls_congr {Tj : VInductiveType} {L L' : List VLevel}
    (h : List.Forall₂ (· ≈ ·) L L') : List.Forall₂ (· ≈ ·) (headLvls Tj L) (headLvls Tj L') := by
  unfold headLvls
  split
  · exact h
  · exact Forall₂.map_iff.2 (Forall₂.of_refl fun _ _ => VLevel.inst_congr (by rfl) h)

theorem RecSpecG.lab_relevel {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls ls' : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) {Δ : List VExpr} (hΔ : ⊢ Δ) {cn ls₀ ps₀ fs₀ ps fs}
    (hp : ps.length = d.params.length)
    (hps : SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps)
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse)
    (h : CtorLabelEq Δ cn ls₀ ps₀ fs₀ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) ps) fs) :
    CtorLabelEq Δ cn ls₀ ps₀ fs₀ c.name (headLvls Tj (d.recLevels.map (·.inst ls')))
      (headPs Tj (d.recLevels.map (·.inst ls')) ps) fs := by
  rcases hr with hr | hr
  · rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested] at h ⊢
    have hlsR' : ∀ l ∈ d.recLevels.map (·.inst ls'), l.WF LModel.U := by
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls'
    have heqR : List.Forall₂ (· ≈ ·) (d.recLevels.map (·.inst ls)) (d.recLevels.map (·.inst ls')) :=
      Forall₂.map_iff.2 (Forall₂.of_refl fun _ _ => VLevel.inst_congr (by rfl) heq)
    exact h.relevel_r hlsR' heqR
  · exact hr.1.lab_relevel hq hls hls' heq hΔ hp hps h

theorem take_split_tele {U' : Nat} {Q : List VExpr} (h0 : OnCtx Q.reverse (LModel.env.IsType U'))
    {k : Nat} (hk : k < Q.length) :
    OnCtx (Q.take k).reverse (LModel.env.IsType U') ∧
      ∃ u, LModel.env.HasType U' (Q.take k).reverse Q[k] (.sort u) := by
  have e : Q = Q.take k ++ Q[k] :: Q.drop (k+1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [e, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h0
  exact ⟨(onCtx_append_right h0).1, (onCtx_append_right h0).2⟩

/-- The recursor case of `Interp.relevel`, its induction hypotheses at the per-node witnesses,
the leaves and their codes taken as hypotheses. -/
theorem relevel_recCase {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {rn : Name} {ls : List VLevel}
    {d j Tj} {σ ρ} {m cs : TShape} {dom dcod : List Nat → TShape} {wq wc wfs}
    (hr : RecSpecG rn d j Tj) (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) (hle : m.LE Δ cs)
    (ihd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      pre.length < (recArgTys d j Tj ls).length →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ teleCtx (recArgTys d j Tj ls) pre.length → ⊢ Γ'' →
        SubstEq Γ'' .id .id (teleCtx (recArgTys d j Tj ls) pre.length) →
        (∀ {{i A}}, Lookup (teleCtx (recArgTys d j Tj ls) pre.length) i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (recArgTys d j Tj ls) pre.length) →
        teleCtx (recArgTys d j Tj ls) pre.length ⊢ teleEntry (recArgTys d j Tj ls) pre.length : T →
        VEnv.EqUpToLevels LModel.U (teleEntry (recArgTys d j Tj ls) pre.length) e'' →
        Interp Δ Γ'' e'' (pathStage pre) (pathVal pre) (dom path))
    (ihl : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ ((iotaCtx d (wc path)).map (·.instL ls)).reverse →
        ⊢ Γ'' → SubstEq Γ'' .id .id ((iotaCtx d (wc path)).map (·.instL ls)).reverse →
        (∀ {{i A}}, Lookup ((iotaCtx d (wc path)).map (·.instL ls)).reverse i A →
          ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (iotaStage d (es.map (·.tm)) (wfs path)) (iotaStage d (es.map (·.tm)) (wfs path))
          ((iotaCtx d (wc path)).map (·.instL ls)).reverse →
        ((iotaCtx d (wc path)).map (·.instL ls)).reverse ⊢
          (iotaBody d (wq path) (wc path)).instL ls : T →
        VEnv.EqUpToLevels LModel.U ((iotaBody d (wq path) (wc path)).instL ls) e'' →
        Interp Δ Γ'' e'' (iotaStage d (es.map (·.tm)) (wfs path))
          (iotaVal d (wc path).fields.length (fieldSrc d ls (wc path)) (es.map (·.inp)))
          (leafOut es))
    (ihc : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ (recArgTys d j Tj ls).reverse → ⊢ Γ'' →
        SubstEq Γ'' .id .id (recArgTys d j Tj ls).reverse →
        (∀ {{i A}}, Lookup (recArgTys d j Tj ls).reverse i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage es) (pathStage es) (recArgTys d j Tj ls).reverse →
        (recArgTys d j Tj ls).reverse ⊢ recCod d j Tj : T →
        VEnv.EqUpToLevels LModel.U (recCod d j Tj) e'' →
        Interp Δ Γ'' e'' (pathStage es) (pathVal es) (dcod path))
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const rn ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  have hlen' : ls'.length = d.recUVars := (Lean4Lean.List.Forall₂.length_eq h3).symm.trans hlen
  have hTs := hr.tele' hls
  have h0 := hr.tele
  have hlR : (recArgTys d j Tj ls').length = (recArgTys d j Tj ls).length := by simp [recArgTys]
  have hcs' : CurriedI (fun _ _ _ _ => True) Δ [] [] (recArgTys d j Tj ls') cs :=
    CurriedI.relevel_true h0 hls h2 h3 _ [] rfl hΔ ArgsEq.nil D.wf D.curried
  have hargs {path es} (hf : cs.follow path = some es)
      (hl : es.length ≤ (recArgTys d j Tj ls).length) :
      ArgsEq Δ ((recArgTys d j Tj ls).take es.length) (es.map (·.tm)) (es.map (·.tm)) := by
    have : ArgsEq Δ ([] ++ (recArgTys d j Tj ls).take es.length) ([] ++ es.map (·.tm))
        ([] ++ es.map (·.tm)) :=
      CurriedI.follow_argsEq' hTs hΔ _ [] rfl ArgsEq.nil D.wf D.curried hf hl
    simpa only [List.nil_append] using this
  have hfull {path es} (hf : cs.follow path = some es)
      (hl : es.length = (recArgTys d j Tj ls).length) :
      ArgsEq Δ (recArgTys d j Tj ls) (es.map (·.tm)) (es.map (·.tm)) := by
    have := hargs hf (Nat.le_of_eq hl)
    rwa [hl, List.take_of_length_le (Nat.le_refl _)] at this
  have hpre {path pre e} (hf : cs.follow path = some (pre ++ [e]))
      (hl : pre.length < (recArgTys d j Tj ls).length) :
      SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (recArgTys d j Tj ls) pre.length) := by
    have hA := hargs hf (by simp; omega)
    simp only [List.length_append, List.length_singleton] at hA
    rw [List.take_succ_eq_append_getElem hl, List.map_append, List.map_singleton] at hA
    exact hA.init.2.2
  have hlsR' : ∀ l ∈ d.recLevels.map (·.inst ls'), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst h2
  have heqR : List.Forall₂ (· ≈ ·) (d.recLevels.map (·.inst ls)) (d.recLevels.map (·.inst ls')) :=
    Forall₂.map_iff.2 (Forall₂.of_refl fun _ _ => VLevel.inst_congr (by rfl) h3)
  refine .recConst (dom := dom) (dcod := dcod) (wq := wq) (wc := wc) (wf := wfs) hr hδ hi h2 hlen'
    hcs' D.wf (fun path pre e hf hl => ?_) (fun path pre e hf hl => ?_)
    (fun path es hf hl => ?_) (fun path es hf hl => ?_) (fun path es hf hl => ?_)
    (fun path es hf hl => ?_) hle
  · rw [hlR] at hl
    have W' := hpre hf hl
    have hk : pre.length < (recArgTys0 d j Tj).length := by simpa [recArgTys] using hl
    obtain ⟨hctx, u, hR⟩ := take_split_tele h0 hk
    unfold recArgTys at W' ⊢
    rw [teleCtx_map] at W' ⊢
    rw [teleEntry_map hk]
    have := ihd path pre e hf (by simpa [recArgTys] using hl)
      (Γ'' := ((recArgTys0 d j Tj).take pre.length).reverse.map (·.instL ls'))
      (e'' := ((recArgTys0 d j Tj)[pre.length]).instL ls') (T := .sort (u.inst ls))
      (by unfold recArgTys; rw [teleCtx_map]; exact hctx.instL hls) (hctx.instL h2)
      (by unfold recArgTys; rw [teleCtx_map]; exact SubstEq.id_relevel hls h2 h3 hctx)
      (by
        unfold recArgTys; rw [teleCtx_map]; intro i A hl
        exact Lookup.exists_of_lt (by simpa using hl.lt))
      (by unfold recArgTys; rw [teleCtx_map]; exact W')
      (by unfold recArgTys; rw [teleCtx_map, teleEntry_map hk]; exact hR.instL hls)
      (by unfold recArgTys; rw [teleEntry_map hk]; exact .instL_expr hls h2 h3 _)
    simpa using this
  · rw [hlR] at hl
    have W' := hpre hf hl
    have hk : pre.length < (recArgTys0 d j Tj).length := by simpa [recArgTys] using hl
    obtain ⟨hctx, u, hR⟩ := take_split_tele h0 hk
    obtain ⟨hty, hsl⟩ := D.domSlot path pre e hf hl
    refine ⟨hty, hsl.conv ?_⟩
    unfold recArgTys at W' ⊢
    rw [teleEntry_map hk, teleEntry_map hk]
    rw [teleCtx_map] at W'
    exact (TyEq.step ((hR.instL_r henv hctx hls h2 h3).Lsubst hΔ W')).symm
  · rw [hlR] at hl
    obtain ⟨hq, ⟨hrel, hne, k, lsc, psc, fl, fv, hx, hcl⟩ | ⟨h1, h1', h3', h4, h5, h6⟩ |
      ⟨e1, e2, e3, e, he, hcl⟩⟩ := D.wit path es hf hl
    · have hA := hfull hf hl
      have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
      have hlp : ((es.map (·.tm)).take d.params.length).length = d.params.length := by
        rw [List.length_take, hA.1]; simp [recNB] at hpl ⊢; omega
      exact ⟨hq, .inl ⟨(ind_rel_congr heqR).trans hrel, hne, k, lsc, psc, fl, fv, hx,
        hr.lab_relevel hls h2 h3 hq hΔ hlp (params_substEq hA).left hcl⟩⟩
    rotate_left
    · have hA := hfull hf hl
      have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
      have hlp : ((es.map (·.tm)).take d.params.length).length = d.params.length := by
        rw [List.length_take, hA.1]; simp [recNB] at hpl ⊢; omega
      have h1 := hr.lab_relevel hls h2 h3 hq hΔ hlp (params_substEq hA).left hcl
      have h0 := ((hr.lab_relevel hls h2 h3 hq hΔ hlp (params_substEq hA).left
        hcl.refl_l).symm hΔ).trans hΔ h1
      refine ⟨hq, .inr (.inr ⟨(ind_rel_congr heqR).trans e1, e2, fun hc k hk => ?_, e, he, h0⟩)⟩
      exact (e3 hc k hk).congr (headLvls_congr heqR)
    · have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
        intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
      have hc := (hr.own_of_rel hls h1).1.ctors hq
      refine ⟨hq, .inr (.inl ⟨(ind_rel_congr heqR).trans h1, h1', fun k f hf => ?_, h4, ?_,
        fun i a b ha hb => ?_⟩)⟩
      · rcases h3' k f hf with h3' | h3'
        · left
          have e := VLevel.inst_congr (l := f.level) (by rfl) (forall₂_equiv_symm heqR)
          exact VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 e).trans (VLevel.equiv_def'.1 h3'))
        · exact .inr h3'
      · have := SubstEq.instL_congr hΔ hlsR hlsR' heqR hc.1.tele (by rw [← ctorTele_eq]; exact h5)
        rwa [← ctorTele_eq] at this
      · have hdf := h6 i a b ha hb
        have hlt : recNB d + i < (recArgTys d j Tj ls).length := by
          have := (List.getElem?_eq_some_iff.1 hb).1; simpa [hl] using this
        have hk' : recNB d + i < (recArgTys0 d j Tj).length := by simpa [recArgTys] using hlt
        obtain ⟨hctx, u, hR⟩ := take_split_tele h0 hk'
        have hA := hfull hf hl
        have hpre := (show ArgsEq Δ ((recArgTys d j Tj ls).take (recNB d + i) ++
            (recArgTys d j Tj ls).drop (recNB d + i)) (es.map (·.tm)) (es.map (·.tm)) by
          rw [List.take_append_drop]; exact hA).takeLen
        rw [List.length_take, Nat.min_eq_left (by omega)] at hpre
        have W' : SubstEq Δ (Subst.dflt.consList ((es.map (·.tm)).take (recNB d + i)))
            (Subst.dflt.consList ((es.map (·.tm)).take (recNB d + i)))
            (teleCtx (recArgTys d j Tj ls) (recNB d + i)) := hpre.2.2
        -- the constructor's index at the other levels
        have hlenL : (d.recLevels.map (·.inst ls)).length = d.uvars := by
          simp [VInductDecl.recLevels_length]
        have hres := hc.1.res hlsR hlenL
        have hiI : i < (wc path).indices.length := (List.getElem?_eq_some_iff.1 ha).1
        have hrl : (ctorResArgs d (wc path) (d.recLevels.map (·.inst ls))).length =
            (indTele d Tj (d.recLevels.map (·.inst ls))).length := by
          simp [ctorResArgs, indTele, bvars, hc.1.indLen]; omega
        have hty := SubstEq.getElemDF' (Δ := []) (As := (indTele d Tj (d.recLevels.map
          (·.inst ls))).reverse) _ rfl (by simpa using hres) (by simpa using hrl)
          (by simpa using hrl) (d.params.length + i) (by simp [ctorResArgs, bvars]; omega)
          (by simp [ctorResArgs, bvars]; omega) (by simp [indTele, ← hc.1.indLen]; omega)
        have ea : (ctorResArgs d (wc path) (d.recLevels.map (·.inst ls)))[d.params.length + i]'(by
            simp [ctorResArgs, bvars]; omega) = a.instL (d.recLevels.map (·.inst ls)) := by
          simp [ctorResArgs, List.getElem_append_right, bvars, Option.some.inj
            ((List.getElem?_eq_getElem hiI).symm.trans ha)]
        rw [ea] at hty
        have hcl := closedN_of_typed (hc.tele' hlsR) hty.hasType.1
        have he := VEnv.EqUpToLevels.instL_expr hlsR hlsR' heqR a
        have e1 := h5.eqUpToLevels hΔ he (by simpa using hcl)
        have hdf' := (VEnv.IsDefEq.eqUpToLevels henv hΔ hdf.symm e1).symm
        unfold recArgTys at W' hdf' ⊢
        rw [teleCtx_map] at W'
        rw [teleEntry_map hk'] at hdf' ⊢
        exact (TyEq.step ((hR.instL_r henv hctx hls h2 h3).Lsubst hΔ W')).defeqDF hdf'
  · rw [hlR] at hl
    have hq := (D.wit path es hf hl).1
    obtain ⟨B, hB⟩ := hr.body' hls hq
    have hΞ := hr.ctx hq
    have hsrc : fieldSrc d ls' (wc path) = fieldSrc d ls (wc path) := by
      unfold fieldSrc; rw [ind_rel_congr heqR]
    rw [hsrc]
    exact ihl path es hf hl (T := B) (hr.ctx' hls hq) (hr.ctx' h2 hq)
      (by rw [← List.map_reverse, ← List.map_reverse]; exact SubstEq.id_relevel hls h2 h3 hΞ)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa using hl.lt))
      ((D.wit path es hf hl).stage_substEq hr hls hΔ (hfull hf hl)) hB
      (.instL_expr hls h2 h3 _)
  · rw [hlR] at hl
    obtain ⟨u, hcod⟩ := hr.cod
    have hcod' : (recArgTys d j Tj ls).reverse ⊢ recCod d j Tj : .sort (u.inst ls) := by
      have := hcod.instL hls
      rwa [recCod_instL, List.map_reverse] at this
    have hcw := (hcod'.levelWF (VEnv.CtxStrong.strong henv hTs).levelWF).1
    exact ihc path es hf hl hTs (hr.tele' h2)
      (by
        unfold recArgTys
        rw [← List.map_reverse, ← List.map_reverse]; exact SubstEq.id_relevel hls h2 h3 h0)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa [recArgTys] using hl.lt))
      (hfull hf hl).2.2 hcod' (.of_levelWF hcw)
  · rw [hlR] at hl
    obtain ⟨hty, hsl⟩ := D.codSlot path es hf hl
    refine ⟨hty, hsl.defeq hΔ ?_⟩
    have ht0 := hr.app_typed hls hlen (hfull hf hl)
    have hw0 := (levelWF_appN (ht0.levelWF (VEnv.CtxStrong.strong henv hΔ).levelWF).1).2
    exact VEnv.IsDefEq.eqUpToLevels henv hΔ ht0 (eqUpToLevels_appN (.const hls h2 h3) hw0)

/-! ## The quotient's constants at equivalent levels -/

theorem forall₂_equiv_single {ls ls' : List VLevel} {u : VLevel} (hls : ls = [u])
    (heq : List.Forall₂ (· ≈ ·) ls ls') : ∃ u', ls' = [u'] ∧ u ≈ u' := by
  subst hls; cases heq with | cons h t => cases t; exact ⟨_, rfl, h⟩

theorem forall₂_equiv_pair {ls ls' : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (heq : List.Forall₂ (· ≈ ·) ls ls') : ∃ u' v', ls' = [u', v'] ∧ u ≈ u' ∧ v ≈ v' := by
  subst hls; cases heq with | cons h t => cases t with | cons h' t' => cases t'; exact ⟨_, _, rfl, h, h'⟩

theorem MkLabelEq.relevel_r {Δ : List VExpr} {ls₀ ls ls' : List VLevel} {as₀ as : List VExpr}
    (h : MkLabelEq Δ ls₀ as₀ ls as) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') : MkLabelEq Δ ls₀ as₀ ls' as := by
  obtain ⟨hq, h1, hl, hls₀, _, h5, h6, W⟩ := h
  exact ⟨hq, h1, forall₂_equiv_trans hl heq, hls₀, hls', h5, h6, W⟩

/-- **A curried `Quot` shape at equivalent levels.** -/
theorem Curried.relevel_quot (hq : QuotSpec) {ls ls' : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U) (hlen : ls.length = 1)
    (heq : List.Forall₂ (· ≈ ·) ls ls') :
    ∀ (Rs Q : List VExpr), Q ++ Rs = quotTy0 → ∀ {Δ p} {m : TShape}, ⊢ Δ →
      ArgsEq Δ (Q.map (·.instL ls)) p p → m.WF Δ →
      Curried (quotOut ls) Δ p (Rs.map (·.instL ls)) m →
      Curried (quotOut ls') Δ p (Rs.map (·.instL ls')) m
  | [], Q, hQ, Δ, p, m, hΔ, hp, _, h => by
    simp only [List.append_nil] at hQ; subst hQ
    exact h.trans hΔ (TShape.quotAtom_le ⟨hq, hlen, heq, hls, hls', by simpa using hp.1,
      by simpa using hp.1, hp.2.2⟩)
  | R :: Rs, Q, hQ, Δ, p, m, hΔ, hp, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    have h0 := hq.quotTele
    rw [← hQ] at h0
    obtain ⟨u, hR⟩ := tele_entry' h0
    have hQ0 : OnCtx Q.reverse (LModel.env.IsType 1) :=
      (onCtx_append_right (A := Rs.reverse)
        (by simpa using h0 : OnCtx (Rs.reverse ++ R :: Q.reverse) _)).1
    have hRR := (hR.instL_r henv hQ0 hls hls' heq).Lsubst hΔ
      (by have := hp.2.2; rwa [← List.map_reverse] at this)
    refine .inr ⟨n, A, g, rfl, hA.trans (.step hRR), fun e he => ⟨(hg e he).1, ?_⟩⟩
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    have hR' : (Q.map (·.instL ls)).reverse ⊢ R.instL ls : .sort (u.inst ls) := by
      have := hR.instL hls; rwa [List.map_reverse] at this
    have hp' : ArgsEq Δ ((Q ++ [R]).map (·.instL ls)) (p ++ [e.tm]) (p ++ [e.tm]) := by
      rw [List.map_append, List.map_singleton]; exact hp.snoc hR' (hA.defeqDF htm)
    exact Curried.relevel_quot hq hls hls' hlen heq Rs (Q ++ [R]) (by simp [← hQ]) hΔ hp' hout
      (hg e he).2

/-- **A curried `Quot.mk` shape at equivalent levels.** -/
theorem CurriedI.relevel_mk (hq : QuotSpec) {ls ls' : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') (rel : Bool) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = mkTy0 →
      ∀ {Δ p xs} {m : TShape}, ⊢ Δ → ArgsEq Δ (Q.map (·.instL ls)) p p → m.WF Δ →
      CurriedI (mkOut ls rel) Δ p xs (Rs.map (·.instL ls)) m →
      CurriedI (mkOut ls' rel) Δ p xs (Rs.map (·.instL ls')) m
  | [], Q, hQ, Δ, p, xs, m, hΔ, hp, _, h => by
    rcases h with hb | ⟨hr, k, lsm, as, y, rfl, hl, hw, hf⟩
    · exact .inl hb
    exact .inr ⟨hr, k, lsm, as, y, rfl, hl.relevel_r hls' heq, hw, hf⟩
  | R :: Rs, Q, hQ, Δ, p, xs, m, hΔ, hp, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    have h0 := hq.mkTele
    rw [← hQ] at h0
    obtain ⟨u, hR⟩ := tele_entry' h0
    have hQ0 : OnCtx Q.reverse (LModel.env.IsType 1) :=
      (onCtx_append_right (A := Rs.reverse)
        (by simpa using h0 : OnCtx (Rs.reverse ++ R :: Q.reverse) _)).1
    have hRR := (hR.instL_r henv hQ0 hls hls' heq).Lsubst hΔ
      (by have := hp.2.2; rwa [← List.map_reverse] at this)
    refine .inr ⟨n, A, g, rfl, hA.trans (.step hRR), fun e he => ?_⟩
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    have hR' : (Q.map (·.instL ls)).reverse ⊢ R.instL ls : .sort (u.inst ls) := by
      have := hR.instL hls; rwa [List.map_reverse] at this
    have hp' : ArgsEq Δ ((Q ++ [R]).map (·.instL ls)) (p ++ [e.tm]) (p ++ [e.tm]) := by
      rw [List.map_append, List.map_singleton]; exact hp.snoc hR' (hA.defeqDF htm)
    exact CurriedI.relevel_mk hq hls hls' heq rel Rs (Q ++ [R]) (by simp [← hQ]) hΔ hp'
      (m := e.out.T) hout (hg e he)

theorem mkOut_entries {ls : List VLevel} {rel : Bool} {Δ p xs} {m : TShape}
    (h : mkOut ls rel Δ p xs m) : m.entries = [] := by
  rcases h with hb | ⟨_, k, ls', as, y, rfl, _⟩
  · obtain ⟨k, x⟩ := m
    have : x = .bot := hb; subst this
    cases k <;> rfl
  · rfl

theorem QuotSpec.quotCtx0Tele (hq : QuotSpec) : OnCtx quotCtx0.reverse (LModel.env.IsType 2) := by
  have h := hq.liftTele
  have e : liftTy0 = liftTy0.take 5 ++ liftTy0.drop 5 := (List.take_append_drop ..).symm
  rw [e, List.reverse_append] at h
  have h5 := onCtx_append_right h
  rw [quotCtx0, List.reverse_append]
  refine ⟨h5, .param 0, .bvar ?_⟩
  exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl) rfl

theorem QuotSpec.lift_typed (hq : QuotSpec) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = 2) : [] ⊢ .const ``Quot.lift ls : .foralls (liftArgTys ls) (.bvar 3) := by
  have h : [] ⊢ .const ``Quot.lift ls : quotLiftConst.type.instL ls :=
    .constDF hq.liftC hls hls hlen (forall₂_equiv_refl ls)
  rwa [quotLiftConst_type, instL_foralls'] at h

theorem QuotSpec.lift_app_typed (hq : QuotSpec) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = 2) {Δ ts : List VExpr}
    (hts : ArgsEq Δ (liftArgTys ls) ts ts) :
    Δ ⊢ .appN (.const ``Quot.lift ls) ts : (VExpr.bvar 3).subst (Subst.dflt.consList ts) := by
  have h0 := hq.lift_typed hls hlen
  have h1 : Δ ⊢ .const ``Quot.lift ls : (VExpr.foralls (liftArgTys ls) (.bvar 3)).subst
      Subst.dflt := by rw [VExpr.closed_subst henv h0]; exact h0.weak0 henv
  exact VEnv.HasType.appN_substT (Δ := []) h1 hts.1 (by simpa using hts.2.2)

theorem beta_lookup {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v]) :
    Lookup (liftArgTys ls).reverse 3 (.sort v) := by
  subst hls
  exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl) rfl

theorem relevel_quotCase {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u : VLevel}
    {σ ρ} {m c : TShape} (hq : QuotSpec) (hls : ls = [u]) (hu : u.WF LModel.U)
    (hc : Curried (quotOut ls) Δ [] (quotArgTys ls) c) (hw : c.WF Δ) (hle : m.LE Δ c)
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const ``Quot ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  obtain ⟨u', rfl, hu'⟩ := forall₂_equiv_single hls h3
  exact .quotConst hq rfl (h2 u' (.head _))
    (Curried.relevel_quot hq (hq.lsWF hls hu) h2 (by simp [hls]) h3 _ [] rfl hΔ ArgsEq.nil hw hc)
    hw hle

theorem relevel_mkCase {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u : VLevel}
    {σ ρ} {m cs : TShape} {dom : List Nat → TShape} (hq : QuotSpec) (hls : ls = [u])
    (hu : u.WF LModel.U)
    (hcs : CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) cs) (hw : cs.WF Δ)
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hle : m.LE Δ cs)
    (ih : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ teleCtx (mkArgTys ls) pre.length → ⊢ Γ'' →
        SubstEq Γ'' .id .id (teleCtx (mkArgTys ls) pre.length) →
        (∀ {{i A}}, Lookup (teleCtx (mkArgTys ls) pre.length) i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (mkArgTys ls) pre.length) →
        teleCtx (mkArgTys ls) pre.length ⊢ teleEntry (mkArgTys ls) pre.length : T →
        VEnv.EqUpToLevels LModel.U (teleEntry (mkArgTys ls) pre.length) e'' →
        Interp Δ Γ'' e'' (pathStage pre) (pathVal pre) (dom path))
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const ``Quot.mk ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  have hl := hq.lsWF hls hu
  obtain ⟨u', hls', hu'⟩ := forall₂_equiv_single hls h3
  have hTs := hq.mkArgTele hls hu
  have hcs' := CurriedI.relevel_mk hq hl h2 h3 _ _ [] rfl hΔ ArgsEq.nil hw hcs
  rw [Univ.sound hu'] at hcs'
  have h0 := hq.mkTele
  have hargs {path pre e} (hf : cs.follow path = some (pre ++ [e])) :
      pre.length < mkTy0.length ∧
      SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (mkArgTys ls) pre.length) := by
    have hA : ArgsEq Δ ((mkArgTys ls).take (pre.length + 1)) ((pre ++ [e]).map (·.tm))
        ((pre ++ [e]).map (·.tm)) := by
      have := CurriedI.follow_argsEq hTs mkOut_entries hΔ _ [] rfl ArgsEq.nil hw hcs hf
      simp only [List.length_append, List.length_singleton] at this
      exact this
    have hlt : pre.length < mkTy0.length := by
      have := hA.1; simp [mkArgTys] at this ⊢; omega
    refine ⟨hlt, ?_⟩
    have hlt' : pre.length < (mkArgTys ls).length := by simpa [mkArgTys] using hlt
    rw [List.take_succ_eq_append_getElem hlt', List.map_append, List.map_singleton] at hA
    exact hA.init.2.2
  refine .mkConst (dom := dom) hq hls' (h2 u' (by simp [hls'])) hcs' hw (fun path pre e hf => ?_)
    (fun path pre e hf => ?_) hle
  · obtain ⟨hlt, W'⟩ := hargs hf
    obtain ⟨hctx, w, hR⟩ := take_split_tele h0 hlt
    rw [teleCtx_map] at W' ⊢
    rw [teleEntry_map hlt]
    have := ih path pre e hf (Γ'' := (mkTy0.take pre.length).reverse.map (·.instL ls'))
      (e'' := (mkTy0[pre.length]).instL ls') (T := .sort (w.inst ls))
      (by rw [teleCtx_map]; exact hctx.instL hl) (hctx.instL h2)
      (by rw [teleCtx_map]; exact SubstEq.id_relevel hl h2 h3 hctx)
      (by
        rw [teleCtx_map]; intro i A hl
        exact Lookup.exists_of_lt (by simpa using hl.lt))
      (by rw [teleCtx_map]; exact W')
      (by rw [teleCtx_map, teleEntry_map hlt]; exact hR.instL hl)
      (by rw [teleEntry_map hlt]; exact .instL_expr hl h2 h3 _)
    simpa using this
  · obtain ⟨hlt, W'⟩ := hargs hf
    obtain ⟨hctx, w, hR⟩ := take_split_tele h0 hlt
    obtain ⟨hty, hsl⟩ := hs path pre e hf
    refine ⟨hty, hsl.conv ?_⟩
    rw [teleEntry_map hlt, teleEntry_map hlt]
    rw [teleCtx_map] at W'
    exact (TyEq.step ((hR.instL_r henv hctx hl h2 h3).Lsubst hΔ W')).symm

theorem relevel_liftCase {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u v : VLevel}
    {σ ρ} {m cs : TShape} {dom dcod : List Nat → TShape} {wa : List Nat → VExpr}
    (hq : QuotSpec) (hls : ls = [u, v]) (hu : u.WF LModel.U) (hv : v.WF LModel.U)
    (D : LiftData Δ ls u cs dom dcod wa) (hle : m.LE Δ cs)
    (ihd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      pre.length < (liftArgTys ls).length →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ teleCtx (liftArgTys ls) pre.length → ⊢ Γ'' →
        SubstEq Γ'' .id .id (teleCtx (liftArgTys ls) pre.length) →
        (∀ {{i A}}, Lookup (teleCtx (liftArgTys ls) pre.length) i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (liftArgTys ls) pre.length) →
        teleCtx (liftArgTys ls) pre.length ⊢ teleEntry (liftArgTys ls) pre.length : T →
        VEnv.EqUpToLevels LModel.U (teleEntry (liftArgTys ls) pre.length) e'' →
        Interp Δ Γ'' e'' (pathStage pre) (pathVal pre) (dom path))
    (ihl : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ (quotCtx ls).reverse → ⊢ Γ'' →
        SubstEq Γ'' .id .id (quotCtx ls).reverse →
        (∀ {{i A}}, Lookup (quotCtx ls).reverse i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (liftStage (es.map (·.tm)) (wa path)) (liftStage (es.map (·.tm)) (wa path))
          (quotCtx ls).reverse →
        (quotCtx ls).reverse ⊢ .app (.bvar 2) (.bvar 0) : T →
        VEnv.EqUpToLevels LModel.U (.app (.bvar 2) (.bvar 0)) e'' →
        Interp Δ Γ'' e'' (liftStage (es.map (·.tm)) (wa path))
          (Valuation.ofList (liftList (es.map (·.inp)))) (leafOut es))
    (ihc : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ (liftArgTys ls).reverse → ⊢ Γ'' →
        SubstEq Γ'' .id .id (liftArgTys ls).reverse →
        (∀ {{i A}}, Lookup (liftArgTys ls).reverse i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage es) (pathStage es) (liftArgTys ls).reverse →
        (liftArgTys ls).reverse ⊢ .bvar 3 : T →
        VEnv.EqUpToLevels LModel.U (.bvar 3) e'' →
        Interp Δ Γ'' e'' (pathStage es) (pathVal es) (dcod path))
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const ``Quot.lift ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  have hl : ∀ l ∈ ls, l.WF LModel.U := by subst hls; simp [hu, hv]
  obtain ⟨u', v', hls', hu', hv'⟩ := forall₂_equiv_pair hls h3
  have hu'w : u'.WF LModel.U := h2 u' (by simp [hls'])
  have hv'w : v'.WF LModel.U := h2 v' (by simp [hls'])
  have hTs := hq.liftArgTele hl
  have h0 := hq.liftTele
  have hlR : (liftArgTys ls').length = (liftArgTys ls).length := by simp [liftArgTys]
  have hlen2 : ls.length = 2 := by simp [hls]
  have hcs' : CurriedI (fun _ _ _ _ => True) Δ [] [] (liftArgTys ls') cs :=
    CurriedI.relevel_true h0 hl h2 h3 _ [] rfl hΔ ArgsEq.nil D.wf D.curried
  have hargs {path es} (hf : cs.follow path = some es)
      (hl' : es.length ≤ (liftArgTys ls).length) :
      ArgsEq Δ ((liftArgTys ls).take es.length) (es.map (·.tm)) (es.map (·.tm)) := by
    have : ArgsEq Δ ([] ++ (liftArgTys ls).take es.length) ([] ++ es.map (·.tm))
        ([] ++ es.map (·.tm)) :=
      CurriedI.follow_argsEq' hTs hΔ _ [] rfl ArgsEq.nil D.wf D.curried hf hl'
    simpa only [List.nil_append] using this
  have hfull {path es} (hf : cs.follow path = some es)
      (hl' : es.length = (liftArgTys ls).length) :
      ArgsEq Δ (liftArgTys ls) (es.map (·.tm)) (es.map (·.tm)) := by
    have := hargs hf (Nat.le_of_eq hl')
    rwa [hl', List.take_of_length_le (Nat.le_refl _)] at this
  have hpre {path pre e} (hf : cs.follow path = some (pre ++ [e]))
      (hl' : pre.length < (liftArgTys ls).length) :
      SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (liftArgTys ls) pre.length) := by
    have hA := hargs hf (by rw [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton] at hA
    rw [List.take_succ_eq_append_getElem hl', List.map_append, List.map_singleton] at hA
    exact hA.init.2.2
  refine .liftConst (dom := dom) (dcod := dcod) (wa := wa) hq hls' hu'w hv'w
    hcs' D.wf (fun path pre e hf hl' => ?_) (fun path pre e hf hl' => ?_)
    (fun path es hf hl' => ?_) (fun path es hf hl' => ?_) (fun path es hf hl' => ?_)
    (fun path es hf hl' => ?_) hle
  · rw [hlR] at hl'
    have W' := hpre hf hl'
    have hk : pre.length < liftTy0.length := by simpa [liftArgTys] using hl'
    obtain ⟨hctx, w, hR⟩ := take_split_tele h0 hk
    unfold liftArgTys at W' ⊢
    rw [teleCtx_map] at W' ⊢
    rw [teleEntry_map hk]
    have := ihd path pre e hf (by simpa [liftArgTys] using hl')
      (Γ'' := (liftTy0.take pre.length).reverse.map (·.instL ls'))
      (e'' := (liftTy0[pre.length]).instL ls') (T := .sort (w.inst ls))
      (by unfold liftArgTys; rw [teleCtx_map]; exact hctx.instL hl) (hctx.instL h2)
      (by unfold liftArgTys; rw [teleCtx_map]; exact SubstEq.id_relevel hl h2 h3 hctx)
      (by
        unfold liftArgTys; rw [teleCtx_map]; intro i A hl
        exact Lookup.exists_of_lt (by simpa using hl.lt))
      (by unfold liftArgTys; rw [teleCtx_map]; exact W')
      (by unfold liftArgTys; rw [teleCtx_map, teleEntry_map hk]; exact hR.instL hl)
      (by unfold liftArgTys; rw [teleEntry_map hk]; exact .instL_expr hl h2 h3 _)
    simpa using this
  · rw [hlR] at hl'
    have W' := hpre hf hl'
    have hk : pre.length < liftTy0.length := by simpa [liftArgTys] using hl'
    obtain ⟨hctx, w, hR⟩ := take_split_tele h0 hk
    obtain ⟨hty, hsl⟩ := D.domSlot path pre e hf hl'
    refine ⟨hty, hsl.conv ?_⟩
    unfold liftArgTys at W' ⊢
    rw [teleEntry_map hk, teleEntry_map hk]
    rw [teleCtx_map] at W'
    exact (TyEq.step ((hR.instL_r henv hctx hl h2 h3).Lsubst hΔ W')).symm
  · rw [hlR] at hl'
    rcases D.wit path es hf hl' with ⟨hr, k, lsm, as, y, hx, hml⟩ | ⟨hr, A, hA, ha⟩
    · refine .inl ⟨(by rw [← Univ.sound hu']; exact hr), k, lsm, as, y, hx, ?_⟩
      exact hml.relevel_r (by simpa using hu'w) (.cons hu' .nil)
    · exact .inr ⟨by rw [← Univ.sound hu']; exact hr, A, hA, ha⟩
  · rw [hlR] at hl'
    have hΞ := hq.quotCtx0Tele
    exact ihl path es hf hl' (T := .bvar 3) (hq.quotCtxTele hls hl) (hq.quotCtxTele hls' h2)
      (by rw [← List.map_reverse, ← List.map_reverse]; exact SubstEq.id_relevel hl h2 h3 hΞ)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa using hl.lt))
      ((D.wit path es hf hl').stage_substEq hq hls hl hΔ (hfull hf hl')
        fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          exact (TShape.follow_wf D.wf hf e he).1)
      (hq.body_typed hls hl) (.app .bvar .bvar)
  · rw [hlR] at hl'
    exact ihc path es hf hl' hTs (hq.liftArgTele h2)
      (by
        unfold liftArgTys
        rw [← List.map_reverse, ← List.map_reverse]; exact SubstEq.id_relevel hl h2 h3 h0)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa [liftArgTys] using hl.lt))
      (hfull hf hl').2.2 (.bvar (beta_lookup hls)) .bvar
  · rw [hlR] at hl'
    obtain ⟨hty, hsl⟩ := D.codSlot path es hf hl'
    refine ⟨hty, hsl.defeq hΔ ?_⟩
    have ht0 := hq.lift_app_typed hl hlen2 (hfull hf hl')
    have hw0 := (levelWF_appN (ht0.levelWF (VEnv.CtxStrong.strong henv hΔ).levelWF).1).2
    exact VEnv.IsDefEq.eqUpToLevels henv hΔ ht0 (eqUpToLevels_appN (.const hl h2 h3) hw0)

/-- The type former case of `Interp.relevel`, its induction hypotheses at the per-node witnesses
and the field codes taken as hypotheses. -/
theorem relevel_indCase {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {s : Name} {ls : List VLevel}
    {d t T} {σ ρ} {m cs : TShape} {dom fcs : List Nat → TShape}
    (hT : IndSpec s d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (D : IndData Δ s d T ls cs dom fcs) (hle : m.LE Δ cs)
    (ihd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      pre.length < (indArgTys d T ls).length →
      ∀ {Γ'' : List VExpr} {e'' T' : VExpr}, ⊢ teleCtx (indArgTys d T ls) pre.length → ⊢ Γ'' →
        SubstEq Γ'' .id .id (teleCtx (indArgTys d T ls) pre.length) →
        (∀ {{i A}}, Lookup (teleCtx (indArgTys d T ls) pre.length) i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (indArgTys d T ls) pre.length) →
        teleCtx (indArgTys d T ls) pre.length ⊢ teleEntry (indArgTys d T ls) pre.length : T' →
        VEnv.EqUpToLevels LModel.U (teleEntry (indArgTys d T ls) pre.length) e'' →
        Interp Δ Γ'' e'' (pathStage pre) (pathVal pre) (dom path))
    (ihf : ∀ path es, cs.follow path = some es → es.length = (indArgTys d T ls).length →
      ∀ {Γ'' : List VExpr} {e'' T' : VExpr}, ⊢ (indArgTys d T ls).reverse → ⊢ Γ'' →
        SubstEq Γ'' .id .id (indArgTys d T ls).reverse →
        (∀ {{i A}}, Lookup (indArgTys d T ls).reverse i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage es) (pathStage es) (indArgTys d T ls).reverse →
        (indArgTys d T ls).reverse ⊢ indFields T ls : T' →
        VEnv.EqUpToLevels LModel.U (indFields T ls) e'' →
        Interp Δ Γ'' e'' (pathStage es) (pathVal es) (fcs path))
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const s ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  have hlen' : ls'.length = d.uvars := (Lean4Lean.List.Forall₂.length_eq h3).symm.trans hlen
  have hTs := hT.argTele hls
  have h0 := hT.tele0
  have hlR : (indArgTys d T ls').length = (indArgTys d T ls).length := by simp [indArgTys]
  have hcs' : CurriedI (fun _ _ _ _ => True) Δ [] [] (indArgTys d T ls') cs :=
    CurriedI.relevel_true h0 hls h2 h3 _ [] rfl hΔ ArgsEq.nil D.wf D.curried
  have hargs {path es} (hf : cs.follow path = some es)
      (hl : es.length ≤ (indArgTys d T ls).length) :
      ArgsEq Δ ((indArgTys d T ls).take es.length) (es.map (·.tm)) (es.map (·.tm)) := by
    have : ArgsEq Δ ([] ++ (indArgTys d T ls).take es.length) ([] ++ es.map (·.tm))
        ([] ++ es.map (·.tm)) :=
      CurriedI.follow_argsEq' hTs hΔ _ [] rfl ArgsEq.nil D.wf D.curried hf hl
    simpa only [List.nil_append] using this
  have hpre {path pre e} (hf : cs.follow path = some (pre ++ [e]))
      (hl : pre.length < (indArgTys d T ls).length) :
      SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (indArgTys d T ls) pre.length) := by
    have hA := hargs hf (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton] at hA
    rw [List.take_succ_eq_append_getElem hl, List.map_append, List.map_singleton] at hA
    exact hA.init.2.2
  have hl' : ∀ l ∈ ls', l.WF LModel.U := h2
  refine .indConst (dom := dom) (fcs := fcs) hT h2 hlen' hcs' D.wf (fun path pre e hf hl => ?_)
    (fun path pre e hf hl => ?_) (fun path es hf hl => ?_) (fun path es hf hl => ?_) hle
  · rw [hlR] at hl
    have W' := hpre hf hl
    have hk : pre.length < (d.params ++ T.indices).length := by simpa [indArgTys] using hl
    obtain ⟨hctx, u, hR⟩ := take_split_tele h0 hk
    unfold indArgTys at W' ⊢
    rw [teleCtx_map] at W' ⊢
    rw [teleEntry_map hk]
    have := ihd path pre e hf hl
      (Γ'' := ((d.params ++ T.indices).take pre.length).reverse.map (·.instL ls'))
      (e'' := ((d.params ++ T.indices)[pre.length]).instL ls') (T' := .sort (u.inst ls))
      (by unfold indArgTys; rw [teleCtx_map]; exact hctx.instL hls) (hctx.instL h2)
      (by unfold indArgTys; rw [teleCtx_map]; exact SubstEq.id_relevel hls h2 h3 hctx)
      (by
        unfold indArgTys; rw [teleCtx_map]; intro i A hl
        exact Lookup.exists_of_lt (by simpa using hl.lt))
      (by unfold indArgTys; rw [teleCtx_map]; exact W')
      (by unfold indArgTys; rw [teleCtx_map, teleEntry_map hk]; exact hR.instL hls)
      (by unfold indArgTys; rw [teleEntry_map hk]; exact .instL_expr hls h2 h3 _)
    simpa using this
  · rw [hlR] at hl
    have W' := hpre hf hl
    have hk : pre.length < (d.params ++ T.indices).length := by simpa [indArgTys] using hl
    obtain ⟨hctx, u, hR⟩ := take_split_tele h0 hk
    obtain ⟨hty, hsl⟩ := D.domSlot path pre e hf hl
    refine ⟨hty, hsl.conv ?_⟩
    unfold indArgTys at W' ⊢
    rw [teleEntry_map hk, teleEntry_map hk]
    rw [teleCtx_map] at W'
    exact (TyEq.step ((hR.instL_r henv hctx hls h2 h3).Lsubst hΔ W')).symm
  · rw [hlR] at hl
    obtain ⟨u, hF⟩ := hT.fields_typed hls (ls := ls)
    have hfull := D.argsEq_full hT hls hlen hΔ hf hl
    exact ihf path es hf hl hTs (hT.argTele h2)
      (by
        unfold indArgTys
        rw [← List.map_reverse, ← List.map_reverse]; exact SubstEq.id_relevel hls h2 h3 h0)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa [indArgTys] using hl.lt))
      hfull.2.2 hF (.instL_expr hls h2 h3 _)
  · rw [hlR] at hl
    obtain ⟨hfc, hleaf⟩ := D.leaf path es hf hl
    have hfull := D.argsEq_full hT hls hlen hΔ hf hl
    refine ⟨hfc, hleaf.trans hΔ (TShape.indAtomF_le hΔ ?_ (.refl hfc.wf.1))⟩
    exact ⟨rfl, h3, d, t, T, hT, hls, h2, hlen, by simpa using hfull.1, by simpa using hfull.1,
      by rw [← indArgTys_reverse]; exact hfull.2.2⟩

section
variable (hbody : ∀ {c b ci} {ls ls' : List VLevel}, LModel.δ c = some b →
    LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) → (∀ l ∈ ls', l.WF LModel.U) →
    ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ls' → SoundEq [] (b.instL ls) (b.instL ls'))
include hbody

/-- The constructor case of `Interp.relevel`, its induction hypothesis at the per-node
witnesses taken as a hypothesis. -/
theorem relevel_ctorCase {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {cn : Name} {ls : List VLevel}
    {d t T c} {σ ρ} {m : TShape} {cs : TShape} {dom dcod : List Nat → TShape}
    (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs) (hw : cs.WF Δ)
    (_hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hsc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es))
    (hle : m.LE Δ cs)
    (ih : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ teleCtx (ctorArgTys d c ls) pre.length → ⊢ Γ'' →
        SubstEq Γ'' .id .id (teleCtx (ctorArgTys d c ls) pre.length) →
        (∀ {{i A}}, Lookup (teleCtx (ctorArgTys d c ls) pre.length) i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (ctorArgTys d c ls) pre.length) →
        teleCtx (ctorArgTys d c ls) pre.length ⊢ teleEntry (ctorArgTys d c ls) pre.length : T →
        VEnv.EqUpToLevels LModel.U (teleEntry (ctorArgTys d c ls) pre.length) e'' →
        Interp Δ Γ'' e'' (pathStage pre) (pathVal pre) (dom path))
    (ihc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      ∀ {Γ'' : List VExpr} {e'' T' : VExpr}, ⊢ (ctorArgTys d c ls).reverse → ⊢ Γ'' →
        SubstEq Γ'' .id .id (ctorArgTys d c ls).reverse →
        (∀ {{i A}}, Lookup (ctorArgTys d c ls).reverse i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage es) (pathStage es) (ctorArgTys d c ls).reverse →
        (ctorArgTys d c ls).reverse ⊢ .appN (.const T.name ls) (ctorResArgs d c ls) : T' →
        VEnv.EqUpToLevels LModel.U (.appN (.const T.name ls) (ctorResArgs d c ls)) e'' →
        Interp Δ Γ'' e'' (pathStage es) (pathVal es) (dcod path))
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const cn ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  have hlen' : ls'.length = d.uvars := (Lean4Lean.List.Forall₂.length_eq h3).symm.trans hlen
  have hTs := hc.tele' hls
  have hrel := ind_rel_congr (d := d) h3
  have hcs' := CurriedI.relevel_ctor hc hls h2 hlen h3 _ _ [] rfl hΔ ArgsEq.nil hw hcs
  rw [← hrel] at hcs'
  have h0 := hc.1.tele
  -- the labels along a path, typed along the telescope, and the telescope at both levels
  have hargs {path pre e} (hf : cs.follow path = some (pre ++ [e])) :
      pre.length < (d.params ++ c.fields.map (·.type)).length ∧
      SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (ctorArgTys d c ls) pre.length) := by
    have hA : ArgsEq Δ ((ctorArgTys d c ls).take (pre.length + 1)) ((pre ++ [e]).map (·.tm))
        ((pre ++ [e]).map (·.tm)) := by
      have := CurriedI.follow_argsEq hTs ctorOut_entries hΔ _ [] rfl ArgsEq.nil hw hcs hf
      simp only [List.length_append, List.length_singleton] at this
      exact this
    have hlt : pre.length < (d.params ++ c.fields.map (·.type)).length := by
      have := hA.1; simp [ctorArgTys] at this ⊢; omega
    refine ⟨hlt, ?_⟩
    have hlt' : pre.length < (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hlt
    rw [List.take_succ_eq_append_getElem hlt', List.map_append, List.map_singleton] at hA
    exact hA.init.2.2
  have hsplit {k} (hk : k < (d.params ++ c.fields.map (·.type)).length) :
      OnCtx ((d.params ++ c.fields.map (·.type)).take k).reverse (LModel.env.IsType d.uvars) ∧
      ∃ u, LModel.env.HasType d.uvars ((d.params ++ c.fields.map (·.type)).take k).reverse
        (d.params ++ c.fields.map (·.type))[k] (.sort u) := by
    have e : d.params ++ c.fields.map (·.type) =
        (d.params ++ c.fields.map (·.type)).take k ++
          (d.params ++ c.fields.map (·.type))[k] ::
            (d.params ++ c.fields.map (·.type)).drop (k+1) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    rw [e, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] at h0
    exact ⟨(onCtx_append_right h0).1, (onCtx_append_right h0).2⟩
  -- the result type at the two levels
  have hgen (ls₀ : List VLevel) (h : ls₀.length = d.uvars) :
      (VExpr.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices)).instL ls₀ =
        .appN (.const T.name ls₀) (ctorResArgs d c ls₀) := by
    have hbv : (VExpr.bvars d.params.length c.fields.length).map (·.instL ls₀) =
        VExpr.bvars d.params.length c.fields.length := by simp [VExpr.bvars, VExpr.instL]
    rw [VExpr.instL_appN, List.map_append, hbv]
    simp only [VExpr.instL, ctorResArgs, VLevel.inst_map_id h]
  have hresE : VEnv.EqUpToLevels LModel.U (.appN (.const T.name ls) (ctorResArgs d c ls))
      (.appN (.const T.name ls') (ctorResArgs d c ls')) := by
    rw [← hgen ls hlen, ← hgen ls' hlen']; exact .instL_expr hls h2 h3 _
  have hfull {path es} (hf : cs.follow path = some es)
      (hl : es.length = (ctorArgTys d c ls).length) :
      ArgsEq Δ (ctorArgTys d c ls) (es.map (·.tm)) (es.map (·.tm)) := by
    have := CurriedI.follow_argsEq' hTs hΔ _ [] rfl ArgsEq.nil hw hcs hf (Nat.le_of_eq hl)
    rw [List.nil_append, List.nil_append, hl] at this
    rwa [List.take_of_length_le (by simp [ctorArgTys])] at this
  obtain ⟨u, hres⟩ := hc.1.resTy hls hlen
  rw [ctorTele] at hres
  refine .ctorConst (dom := dom) (dcod := dcod) hc hδ hi h2 hlen' hcs' hw (fun path pre e hf => ?_)
    (fun path pre e hf => ?_) (fun path es hf hl => ?_) (fun path es hf hl => ?_) hle
  rotate_left 2
  · have hl' : es.length = (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hl
    exact ihc path es hf hl' hTs (hc.tele' h2)
      (by unfold ctorArgTys; rw [← List.map_reverse, ← List.map_reverse]
          exact SubstEq.id_relevel hls h2 h3 h0)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa [ctorArgTys] using hl.lt))
      (hfull hf hl').2.2 hres hresE
  · have hl' : es.length = (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hl
    obtain ⟨hty, hsl⟩ := hsc path es hf hl'
    have hx := CurriedI.leaf hcs hf hl'
    refine ⟨hty, hsl.1.rename ?_ ?_, hsl.2.conv ?_⟩
    · rcases hx with hb | ⟨-, k, ls₀, ps₀, fl₀, fv₀, hm, -⟩
      · exact .inl hb
      · exact .inr ⟨k, cn, ls₀, ps₀, fl₀, fv₀, hm⟩
    · rcases hx with hb | ⟨-, k, ls₀, ps₀, fl₀, fv₀, hm, hlab, -⟩
      · exact .of_bot hb
      · obtain ⟨-, -, d₁, t₁, T₁, c₁, hc₁, -, -, hlen₁, hp₁, -, hf₁, -, W₁⟩ :=
          hc.argsEq hls hlen (hfull hf hl')
        have hlab' := hlab.trans hΔ
          ⟨rfl, h3, d₁, t₁, T₁, c₁, hc₁, hls, h2, hlen₁, hp₁, hp₁, hf₁, hf₁, W₁⟩
        rw [hm, ← List.take_append_drop d.params.length (es.map (·.tm))]
        simpa using TShape.ProjNamed.of_label (fv := fv₀) hlab'
    · have W := (hfull hf hl').2.2
      have H₁ := hres.Lsubst hΔ W
      have heq := W.eqUpToLevels hΔ hresE (closedN_of_typed hTs hres)
      exact (TyEq.step (VEnv.IsDefEq.eqUpToLevels henv hΔ H₁ heq)).symm
  · obtain ⟨hlt, W'⟩ := hargs hf
    obtain ⟨hctx, u, hR⟩ := hsplit hlt
    have hlt' : pre.length < (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hlt
    rw [teleCtx_ctor] at W' ⊢
    rw [teleEntry_ctor hlt]
    have := ih path pre e hf (Γ'' := ((d.params ++ c.fields.map (·.type)).take
        pre.length).reverse.map (·.instL ls')) (e'' := ((d.params ++ c.fields.map (·.type))[
          pre.length]).instL ls') (T := .sort (u.inst ls))
      (by rw [teleCtx_ctor]; exact hctx.instL hls) (hctx.instL h2)
      (by rw [teleCtx_ctor]; exact SubstEq.id_relevel hls h2 h3 hctx)
      (by
        rw [teleCtx_ctor]; intro i A hl
        exact Lookup.exists_of_lt (by simpa using hl.lt))
      (by rw [teleCtx_ctor]; exact W')
      (by rw [teleCtx_ctor, teleEntry_ctor hlt]; exact hR.instL hls)
      (by rw [teleEntry_ctor hlt]; exact .instL_expr hls h2 h3 _)
    simpa using this
  · obtain ⟨hlt, W'⟩ := hargs hf
    obtain ⟨hctx, u, hR⟩ := hsplit hlt
    obtain ⟨hty, hsl⟩ := hs path pre e hf
    refine ⟨hty, hsl.conv ?_⟩
    rw [teleEntry_ctor hlt, teleEntry_ctor hlt]
    rw [teleCtx_ctor] at W'
    exact (TyEq.step ((hR.instL_r henv hctx hls h2 h3).Lsubst hΔ W')).symm

omit hbody in
/-- A constant's slot moves to equivalent levels. -/
theorem TShape.Slot.relevel_const {Δ : List VExpr} (hΔ : ⊢ Δ) {c : Name} {ci : VConstant}
    {ls ls' : List VLevel} {a m' : TShape} (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (hlen : ls.length = ci.uvars) (heq : List.Forall₂ (· ≈ ·) ls ls')
    (h : a.Slot Δ (ci.type.instL ls) (.const c ls) m') :
    a.Slot Δ (ci.type.instL ls') (.const c ls') m' := by
  obtain ⟨_, hT⟩ := henv.constWF hc
  have hTT := hT.instL_r henv (Γ := []) trivial hls hls' heq
  have hK : [] ⊢ .const c ls ≡ .const c ls' : ci.type.instL ls := .constDF hc hls hls' hlen heq
  exact ⟨h.1.defeq hΔ h.2 (hK.weak0 henv), h.2.conv (TyEq.step (hTT.symm.weak0 henv))⟩

/-- **The interpretation of a typed term is blind to equivalent levels**, given that the
unfolding table's bodies are. -/
theorem Interp.relevel {Δ : List VExpr} (hΔ : ⊢ Δ) {Γ : List VExpr} {e : VExpr} {σ ρ m}
    (H : Interp Δ Γ e σ ρ m) :
    ∀ {Γ' : List VExpr} {e' T : VExpr}, ⊢ Γ → ⊢ Γ' → SubstEq Γ' .id .id Γ →
      (∀ {{i A}}, Lookup Γ i A → ∃ A', Lookup Γ' i A') → SubstEq Δ σ σ Γ → Γ ⊢ e : T →
      VEnv.EqUpToLevels LModel.U e e' → Interp Δ Γ' e' σ ρ m := by
  induction H with
  | bot => intros; exact .bot
  | bvar hlk h1 =>
    intro Γ' e' T _ _ _ hL _ _ he
    cases he; obtain ⟨_, hlk'⟩ := hL hlk; exact .bvar hlk' h1
  | sort h1 =>
    intro Γ' e' T _ _ _ _ _ _ he
    cases he with | sort _ _ hll => exact .sort (Univ.sound hll ▸ h1)
  | const hδ hi hb hc ha hat hs hle _ iha =>
    intro Γ' e' T hΓ _ _ _ _ ht he
    cases he with | const h1 h2 h3
    obtain ⟨ci, hc', -, hlen⟩ := VEnv.HasType.const_inv henv hΓ ht
    cases hc.symm.trans hc'
    obtain ⟨_, hTt⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial (LModel.δ_typed' hδ hc h1 hlen)
    exact .const hδ hi ((hbody hδ hc h1 h2 hlen h3 ⟨hΔ, .nil, fun h => nomatch h⟩).1 hb) hc
      (iha (Γ' := []) trivial trivial .nil (fun _ _ h => nomatch h) .nil hTt
        (VEnv.EqUpToLevels.instL_expr h1 h2 h3 _)) hat (hs.relevel_const hΔ hc h1 h2 hlen h3) hle
  | indConst hT hls hlen h4 h5 h6 h7 h8 h9 h10 ihd ihf =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_indCase hΔ hT hls hlen ⟨h4, h5, h6, h7, h8, h9⟩ h10 ihd ihf he
  | ctorConst hc hδ hi hls hlen hcs hw hd hs _ hsc hle ih ihc =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_ctorCase hbody hΔ hc hδ hi hls hlen hcs hw hd hs hsc hle ih ihc he
  | recConst hr hδ hi hls hlen h6 h7 h8 h9 h10 h11 h12 h13 h14 ihd ihl ihc =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_recCase hΔ hr hδ hi hls hlen ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩ h14
      ihd ihl ihc he
  | quotConst hq hls hu hc hw hle =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_quotCase hΔ hq hls hu hc hw hle he
  | mkConst hq hls hu hcs hw _ hs hle ih =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_mkCase hΔ hq hls hu hcs hw hs hle ih he
  | liftConst hq hls hu hv h5 h6 h7 h8 h9 h10 h11 h12 h13 ihd ihl ihc =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_liftCase hΔ hq hls hu hv ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩ h13
      ihd ihl ihc he
  | app hF hx hev hle hst ihF iha =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | app hF' ha'
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := ht.app_regular hΓ (.inl rfl)
    have heq := VEnv.IsDefEq.eqUpToLevels henv hΔ (hst.move hΔ W)
      (W.eqUpToLevels hΔ ha' (closedN_of_typed hΓ hAa))
    have ⟨_, hA'⟩ := heq.LisType hΔ
    refine .app (ihF hΓ hΓ' W0 hL W hAF hF') (iha hΓ hΓ' W0 hL W hAa ha') ?_ hle
      ((hst.relevel hΓ hAa ha').ctx W0)
    exact hev.mono hΔ ⟨.refl hA', heq⟩ (.refl hx.wf)
  | lam hA hd hwf hNV hbody hle hAt ihA ihbody =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | lam hA' hb'
    obtain ⟨u, hAty⟩ := hAt
    obtain ⟨-, _, hAb⟩ := ht.lam_regular hΓ (.inl rfl)
    have hAA' := VEnv.IsDefEq.eqUpToLevels henv hΓ hAty hA'
    have hAσ : TyEq Δ (_ : VExpr) _ := .step (hAA'.Lsubst hΔ W)
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAty⟩
    have hAA'' := hAA'.ctx_id hΓ' W0
    have W1 := W0.lift_at hAty (by simpa using hAA'')
    rw [VExpr.id_lift] at W1
    refine .lam (ihA hΓ hΓ' W0 hL W hAty hA') hd ⟨hwf.1, hwf.2.1, hwf.2.2.1.retype hAσ,
      hAσ.refl_r⟩ hNV (fun e he => ?_) ?_ ⟨u, hAA''.hasType.2⟩
    · exact ihbody e he hΓA ⟨hΓ', _, hAA''.hasType.2⟩ W1 (Lookup.cons_transport' hL)
        (.cons W hAty (hwf.2.2.1.1 e he).2.1) hAb hb'
    · exact hle.trans hΔ (TShape.LE.T.2 ⟨.refl hwf.2.2.1, hwf.1, hwf.2.1, hAσ, hwf.2.2.2⟩)
  | forallE hA hd hwf hNV hbody hle hAt hBt ihA ihbody =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | forallE hA' hB'
    obtain ⟨u, hAty⟩ := hAt
    obtain ⟨v, hBty⟩ := hBt
    have hAA' := VEnv.IsDefEq.eqUpToLevels henv hΓ hAty hA'
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAty⟩
    have hBB' := VEnv.IsDefEq.eqUpToLevels henv hΓA hBty hB'
    have hAA'' := hAA'.ctx_id hΓ' W0
    have W1 := W0.lift_at hAty (by simpa using hAA'')
    rw [VExpr.id_lift] at W1
    have hAσ : Δ ⊢ _ ≡ _ : _ := hAA'.Lsubst hΔ W
    have hBσ := hBB'.Lsubst (Θ := _ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hAty)
    refine .forallE (ihA hΓ hΓ' W0 hL W hAty hA') hd ?_ hNV (fun e he => ?_) ?_ ⟨u, hAA''.hasType.2⟩
      ⟨v, hBB'.hasType.2.ctx_id (show ⊢ (_ :: Γ') from ⟨hΓ', _, hAA''.hasType.2⟩) W1⟩
    · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.LdefeqDF_l hBσ).hasType.2⟩, ?_, ?_, trivial⟩
      · exact hwf.2.2.1.conv (.step hAσ.symm)
      refine (hwf.2.2.2.1.forget.retype (.step hAσ)).name fun e he => ?_
      refine (hwf.2.2.2.1.canon e he).conv (.step (u := v) ?_)
      exact VEnv.IsDefEq.LinstDF hΔ (hAσ.LdefeqDF_l hBσ).symm
        (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
    · exact ihbody e he hΓA ⟨hΓ', _, hAA''.hasType.2⟩ W1 (Lookup.cons_transport' hL)
        (.cons W hAty (hwf.2.2.2.1.1 e he).2.1) hBty hB'
    · exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨.step hAσ, .step hBσ⟩, .refl hwf.2.2.1.forget,
        .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)
  | proj _ hy hc hle ih =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | proj he =>
    obtain ⟨_, hAe⟩ := ht.proj_regular hΓ (.inl rfl)
    exact .proj (ih hΓ hΓ' W0 hL W hAe he) hy hc hle

end

end Lean4Lean.Labelled
