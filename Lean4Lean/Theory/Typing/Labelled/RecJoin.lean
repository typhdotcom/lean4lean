import Lean4Lean.Theory.Typing.Labelled.Interp
import Lean4Lean.Theory.Typing.Iota

/-! # Joining recursor shapes

What the directedness of a recursor's interpretation needs that does not mention directedness:
compatibility of two curried shapes from compatibility at the ends of their paths
(`CurriedI.compat_paths'`), the iota rule's stage along a full path as a typed substitution
(`iotaStage_substEq`), and the premises of `Interp.recConst` as one bundle (`RecData`), closed
under substitution and, given compatibility, under joins. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## Paths -/


theorem TShape.subst_subst' {a : TShape} {τ υ : Subst} :
    (a.subst τ).subst υ = a.subst (τ.comp υ) := by
  obtain ⟨n, s⟩ := a
  show Shape.T ((s.subst τ).subst υ) = Shape.T (s.subst (τ.comp υ))
  rw [Shape.subst_subst]

@[simp] theorem TShape.subst_id' {a : TShape} : a.subst .id = a := by
  obtain ⟨n, s⟩ := a; show Shape.T (s.subst .id) = _; rw [Shape.subst_id]

theorem TShape.lift_subst' {a : TShape} {k} {τ : Subst} :
    (a.lift k).subst τ = (a.subst τ).lift k := by
  obtain ⟨n, s⟩ := a
  show Shape.T ((s.lift k).subst τ) = Shape.T ((s.subst τ).lift k)
  rw [Shape.lift_subst]

theorem TShape.Compat.lift_iff {Δ : List VExpr} {a b : TShape} {j j'} (hj : a.1 ≤ j)
    (hj' : b.1 ≤ j') : (a.lift j).Compat Δ (b.lift j') ↔ a.Compat Δ b := by
  rw [Compat.def (k := max j j') (Nat.le_max_left ..) (Nat.le_max_right ..),
    Compat.def (k := max j j') (Nat.le_trans hj (Nat.le_max_left ..))
      (Nat.le_trans hj' (Nat.le_max_right ..))]
  show Shape.Compat Δ ((a.2.lift j).lift _) ((b.2.lift j').lift _) ↔ _
  rw [Shape.lift_lift hj, Shape.lift_lift hj']

theorem TShape.Compat.lift_subst_iff {Δ : List VExpr} {a b : TShape} {j j'} {τ : Subst}
    (hj : a.1 ≤ j) (hj' : b.1 ≤ j') :
    ((a.lift j).subst τ).Compat Δ ((b.lift j').subst τ) ↔ (a.subst τ).Compat Δ (b.subst τ) := by
  rw [lift_subst', lift_subst']; exact lift_iff (a := a.subst τ) (b := b.subst τ) hj hj'

theorem TShape.follow_lam_head {n} {A : VExpr} {g : ShapeFun n} {i : Nat} (hi : i < g.length) :
    (Shape.T (n := n+1) (.lam A g)).follow [i] =
      some [⟨g[i].tm, g[i].inp.T, g[i].out.T⟩] := by
  simp [TShape.follow, TShape.entries, Shape.graph, List.getElem?_map,
    List.getElem?_eq_getElem hi]

theorem TShape.follow_lam_cons {n} {A : VExpr} {g : ShapeFun n} {i : Nat} (hi : i < g.length)
    {path : List Nat} :
    (Shape.T (n := n+1) (.lam A g)).follow (i :: path) =
      (g[i].out.T.follow path).map (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: ·) := by
  simp [TShape.follow, TShape.entries, Shape.graph, List.getElem?_map,
    List.getElem?_eq_getElem hi]

/-- The relation between a path's entries and the lifted shape's. -/
abbrev LiftRel (e e' : Entry TShape) : Prop :=
  ∃ j, e.inp.1 ≤ j ∧ e.out.1 ≤ j ∧ e' = ⟨e.tm, e.inp.lift j, e.out.lift j⟩

theorem map_tm_of_lift : ∀ {pre₀ pre : List (Entry TShape)}, List.Forall₂ LiftRel pre₀ pre →
    pre.map (·.tm) = pre₀.map (·.tm)
  | _, _, .nil => rfl
  | _, _, .cons ⟨_, _, _, rfl⟩ t => by simp only [List.map_cons]; rw [map_tm_of_lift t]

theorem leafOf_lift : ∀ {es es' : List (Entry TShape)} {m : TShape} {K : Nat},
    List.Forall₂ LiftRel es es' → m.1 ≤ K →
    ∃ j, (m.leafOf es).1 ≤ j ∧ (m.lift K).leafOf es' = (m.leafOf es).lift j
  | _, _, m, K, .nil, hK => ⟨K, hK, rfl⟩
  | _, _, _, _, .cons (a := e) ⟨j, _, hj, rfl⟩ t, _ => by
    rw [TShape.leafOf_cons, TShape.leafOf_cons]
    exact leafOf_lift t hj

/-! ## Compatibility from the ends of the paths -/

/-- **Two curried shapes are compatible** when the shapes their full paths end in are, at every
later stage at which the paths' labels are related and their inputs compatible. -/
theorem CurriedI.compat_paths {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Ts : List VExpr} (O : CurriedIOut out Ts) (hTs : ⊢ Ts.reverse) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {Δ p p' xs xs' n} {x y : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p' → List.Forall₂ (TShape.Compat Δ) xs xs' →
      CurriedI out Δ p xs Rs x.T → CurriedI out Δ p' xs' Rs y.T →
      (∀ path es path' es', x.T.follow path = some es → y.T.follow path' = some es' →
        es.length = Rs.length → es'.length = Rs.length →
        ∀ {Θ τ}, ⊢ Θ → SubstEq Θ τ τ Δ →
        ArgsEq Θ Ts ((p ++ es.map (·.tm)).map (·.subst τ))
          ((p' ++ es'.map (·.tm)).map (·.subst τ)) →
        List.Forall₂ (TShape.Compat Θ) ((xs ++ es.map (·.inp)).map (·.subst τ))
          ((xs' ++ es'.map (·.inp)).map (·.subst τ)) →
        TShape.Compat Θ ((x.T.leafOf es).subst τ) ((y.T.leafOf es').subst τ)) →
      x.Compat Δ y
  | [], Q, hQ, Δ, p, p', xs, xs', n, x, y, hΔ, hp, hxs, _, _, hleaf => by
    simp only [List.append_nil] at hQ; subst hQ
    have := hleaf [] [] [] [] rfl rfl rfl rfl hΔ (.id hΔ) (by simpa using hp) (by simpa using hxs)
    simp only [TShape.subst_id'] at this
    exact TShape.Compat.T.1 this
  | R :: Rs, Q, hQ, Δ, p, p', xs, xs', _, x, y, hΔ, hp, hxs, hx, hy, hleaf => by
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; exact .bot_left
    rcases hy with hy | ⟨n', A', g', hye, hA', hg'⟩
    · have hy' : y = .bot := hy; subst hy'; exact .bot_right
    cases hxe; cases hye
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hRR : TyEq Δ (R.subst (Subst.dflt.consList p)) (R.subst (Subst.dflt.consList p')) :=
      .step (hR.Lsubst' hΔ hp.2.2)
    refine ⟨hA.trans (hRR.trans hA'.symm), fun e he e' he' Θ τ hΘ V hlab hin => ?_⟩
    have hAτ : TyEq Θ (A.subst τ) (R.subst (Subst.dflt.consList (p.map (·.subst τ)))) := by
      have := hA.subst hΘ V; rwa [subst_consList_map] at this
    have hp' : ArgsEq Θ (Q ++ [R]) ((p ++ [e.tm]).map (·.subst τ))
        ((p' ++ [e'.tm]).map (·.subst τ)) := by
      simp only [List.map_append, List.map_singleton]
      exact (hp.subst hΘ V).snoc hR (hAτ.defeqDF hlab.2)
    have hxs' : List.Forall₂ (TShape.Compat Θ) ((xs ++ [e.inp.T]).map (·.subst τ))
        ((xs' ++ [e'.inp.T]).map (·.subst τ)) := by
      simp only [List.map_append, List.map_singleton]
      refine Forall₂.append_single (Forall₂.map_iff.2
        (Forall₂.imp hxs fun _ _ _ _ h => h.subst hΘ V)) (TShape.Compat.T.2 hin)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem he'
    refine compat_paths O hTs Rs (Q ++ [R]) (by simp [← hQ]) hΘ hp' hxs'
      (x := g[i].out.subst τ) (y := g'[i'].out.subst τ)
      (CurriedI.subst O hΘ V (hg _ he)) (CurriedI.subst O hΘ V (hg' _ he')) ?_
    intro path es path' es' hf hf' hl hl' Θ' τ' hΘ' V' hargs hinps
    obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full (m := g[i].out.T) (τ := τ) hf
    obtain ⟨es₀', hf₀', rfl⟩ := TShape.follow_subst_full (m := g'[i'].out.T) (τ := τ) hf'
    have h := hleaf (i :: path) (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: es₀) (i' :: path')
      (⟨g'[i'].tm, g'[i'].inp.T, g'[i'].out.T⟩ :: es₀')
      (by rw [TShape.follow_lam_cons hi, hf₀]; rfl) (by rw [TShape.follow_lam_cons hi', hf₀']; rfl)
      (by simpa using hl) (by simpa using hl') hΘ' (V'.comp hΘ' V)
      (by simpa [List.map_append, List.map_map, Function.comp_def, subst_subst, Entry.substT]
        using hargs)
      (by simpa [List.map_append, List.map_map, Function.comp_def, TShape.subst_subst',
        Shape.subst_subst, Entry.substT] using hinps)
    show TShape.Compat Θ' (((g[i].out.T.subst τ).leafOf (es₀.map (Entry.substT τ))).subst τ')
      (((g'[i'].out.T.subst τ).leafOf (es₀'.map (Entry.substT τ))).subst τ')
    rw [TShape.leafOf_subst, TShape.leafOf_subst, TShape.subst_subst', TShape.subst_subst']
    rw [TShape.leafOf_cons, TShape.leafOf_cons] at h
    exact h

/-- The same for two curried shapes from the start of the telescope, at their own levels. -/
theorem CurriedI.compat_paths' {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Ts : List VExpr} (O : CurriedIOut out Ts) (hTs : ⊢ Ts.reverse) {Δ : List VExpr} (hΔ : ⊢ Δ)
    {a b : TShape} (hwa : a.WF Δ) (hwb : b.WF Δ)
    (ha : CurriedI out Δ [] [] Ts a) (hb : CurriedI out Δ [] [] Ts b)
    (hleaf : ∀ path es path' es', a.follow path = some es → b.follow path' = some es' →
      es.length = Ts.length → es'.length = Ts.length →
      ∀ {Θ τ}, ⊢ Θ → SubstEq Θ τ τ Δ →
      ArgsEq Θ Ts ((es.map (·.tm)).map (·.subst τ)) ((es'.map (·.tm)).map (·.subst τ)) →
      List.Forall₂ (TShape.Compat Θ) ((es.map (·.inp)).map (·.subst τ))
        ((es'.map (·.inp)).map (·.subst τ)) →
      TShape.Compat Θ ((a.leafOf es).subst τ) ((b.leafOf es').subst τ)) :
    a.Compat Δ b := by
  have k₁ : a.1 ≤ max a.1 b.1 := Nat.le_max_left ..
  have k₂ : b.1 ≤ max a.1 b.1 := Nat.le_max_right ..
  refine (TShape.Compat.def k₁ k₂).2 <| compat_paths O hTs Ts [] rfl hΔ ArgsEq.nil .nil
    (CurriedI.lift O hΔ (by simp) k₁ hwa ha) (CurriedI.lift O hΔ (by simp) k₂ hwb hb) ?_
  intro path es path' es' hf hf' hl hl' Θ τ hΘ V hargs hinps
  obtain ⟨es₀, hf₀, hr⟩ := TShape.follow_lift k₁ hf
  obtain ⟨es₀', hf₀', hr'⟩ := TShape.follow_lift k₂ hf'
  have htm := map_tm_of_lift hr
  have htm' := map_tm_of_lift hr'
  have hinp : ∀ {l₀ l : List (Entry TShape)}, List.Forall₂ LiftRel l₀ l →
      ∃ js : List Nat, List.Forall₂ (fun (e : Entry TShape) j => e.inp.1 ≤ j) l₀ js ∧
        l.map (·.inp) = List.zipWith (fun (e : Entry TShape) j => e.inp.lift j) l₀ js := by
    intro l₀ l h
    induction h with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons hab _ ih =>
      obtain ⟨j, hj, _, rfl⟩ := hab
      obtain ⟨js, hjs, he⟩ := ih
      exact ⟨j :: js, .cons hj hjs, by simp [he]⟩
  obtain ⟨js, hjs, hie⟩ := hinp hr
  obtain ⟨js', hjs', hie'⟩ := hinp hr'
  have hc0 : List.Forall₂ (TShape.Compat Θ) ((es₀.map (·.inp)).map (·.subst τ))
      ((es₀'.map (·.inp)).map (·.subst τ)) := by
    simp only [List.nil_append, hie, hie'] at hinps
    clear hie hie' hf hf' hf₀ hf₀' hr hr' htm htm' hl hl' hargs
    induction hjs generalizing es₀' js' with
    | nil => cases hjs' <;> cases hinps <;> exact .nil
    | cons hj _ ih =>
      cases hjs' with
      | nil => cases hinps
      | cons hj' t' =>
        simp only [List.zipWith_cons_cons, List.map_cons] at hinps
        cases hinps with
        | cons hh ht => exact .cons ((TShape.Compat.lift_subst_iff hj hj').1 hh) (ih _ _ t' ht)
  have hl0 : es₀.length = Ts.length := (Lean4Lean.List.Forall₂.length_eq hr).trans hl
  have hl0' : es₀'.length = Ts.length := (Lean4Lean.List.Forall₂.length_eq hr').trans hl'
  have h := hleaf path es₀ path' es₀' hf₀ hf₀' hl0 hl0' hΘ V
    (by simpa [htm, htm'] using hargs) hc0
  obtain ⟨j, hj, he⟩ := leafOf_lift hr k₁
  obtain ⟨j', hj', he'⟩ := leafOf_lift hr' k₂
  show TShape.Compat Θ (((a.lift (max a.1 b.1)).leafOf es).subst τ)
    (((b.lift (max a.1 b.1)).leafOf es').subst τ)
  rw [he, he']
  exact (TShape.Compat.lift_subst_iff hj hj').2 h

/-- A curried shape with nothing asked of its leaves is one for a family that holds at the ends of
its full paths. -/
theorem CurriedI.of_paths {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Δ : List VExpr} : ∀ {Rs p xs} {m : TShape},
    CurriedI (fun _ _ _ _ => True) Δ p xs Rs m →
    (∀ path es, m.follow path = some es → es.length = Rs.length →
      out Δ (p ++ es.map (·.tm)) (xs ++ es.map (·.inp)) (m.leafOf es)) →
    CurriedI out Δ p xs Rs m
  | [], p, xs, m, _, hleaf => by
    show out Δ p xs m; simpa [TShape.leafOf] using hleaf [] [] rfl rfl
  | R :: Rs, p, xs, m, h, hleaf => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    refine .inr ⟨n, A, g, rfl, hA, fun e he => of_paths (hg e he) fun path es hf hl => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := hleaf (i :: path) (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: es)
      (by rw [TShape.follow_lam_cons hi, hf]; rfl) (by simp [hl])
    rw [TShape.leafOf_cons] at this
    simpa using this

/-- A curried shape's full paths end in leaves its family holds of. -/
theorem CurriedI.leaf {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Δ : List VExpr} : ∀ {Rs p xs} {m : TShape}, CurriedI out Δ p xs Rs m →
    ∀ {path es}, m.follow path = some es → es.length = Rs.length →
      out Δ (p ++ es.map (·.tm)) (xs ++ es.map (·.inp)) (m.leafOf es)
  | [], p, xs, m, h, path, es, hf, hl => by
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    have h' : out Δ p xs m := h
    simpa [TShape.leafOf] using h'
  | R :: Rs, p, xs, m, h, path, es, hf, hl => by
    cases path with
    | nil => cases hf; cases hl
    | cons i path =>
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · obtain ⟨k, x⟩ := m
      change x = .bot at h; subst h
      simp only [TShape.follow, TShape.entries_bot, List.getElem?_nil] at hf
      cases hf
    rcases Nat.lt_or_ge i g.length with hi | hi
    rotate_left
    · simp only [TShape.follow, TShape.entries, Shape.graph, List.getElem?_map,
        List.getElem?_eq_none hi, Option.map_none] at hf
      cases hf
    rw [TShape.follow_lam_cons hi] at hf
    obtain ⟨es', hf', rfl⟩ := Option.map_eq_some_iff.1 hf
    have := leaf (hg g[i] (List.getElem_mem hi)) hf' (by simpa using hl)
    rw [TShape.leafOf_cons]
    simpa using this

/-! ## The iota rule's stage -/

theorem eq_nil_or_snoc {α : Type _} (l : List α) : l = [] ∨ ∃ l' a, l = l' ++ [a] := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
  · exact .inl h
  · exact .inr ⟨L, b, by rw [h, List.concat_eq_append]⟩

/-- `VEnv.Ctx.SubstEq.getElemDF`, without choice. -/
theorem SubstEq.getElemDF' {Γ Δ : List VExpr} {τ τ' : Subst} :
    ∀ (n : Nat) {As as bs : List VExpr}, as.length = n →
    SubstEq Γ (τ.consList as) (τ'.consList bs) (As.reverse ++ Δ) →
    as.length = As.length → bs.length = As.length → ∀ r (h : r < as.length) (h' : r < bs.length)
      (h'' : r < As.length), Γ ⊢ as[r] ≡ bs[r] : As[r].subst (τ.consList (as.take r))
  | 0, _, as, _, hn, _, _, _, r, h, _, _ => by
    rw [List.eq_nil_of_length_eq_zero hn] at h; exact absurd h (Nat.not_lt_zero _)
  | n + 1, As, as, bs, hn, W, hlen, hlen', r, h, h', h'' => by
    rcases eq_nil_or_snoc as with rfl | ⟨as, a, rfl⟩
    · exact absurd hn.symm (Nat.succ_ne_zero _)
    rcases eq_nil_or_snoc As with rfl | ⟨As, A, rfl⟩
    · rw [List.length_append, List.length_singleton] at hlen; exact absurd hlen (Nat.succ_ne_zero _)
    rcases eq_nil_or_snoc bs with rfl | ⟨bs, b, rfl⟩
    · rw [List.length_append, List.length_singleton] at hlen'
      exact absurd hlen'.symm (Nat.succ_ne_zero _)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen hn hlen'
    rw [Subst.consList_concat, Subst.consList_concat, List.reverse_append] at W
    cases W with | cons W' _ ha =>
    simp only [List.length_append, List.length_singleton] at h h' h''
    rcases Nat.lt_or_ge r as.length with hr | hr
    · have := SubstEq.getElemDF' n hn W' hlen hlen' r hr (by omega) (by omega)
      simp only [List.getElem_append_left hr, List.getElem_append_left (show r < bs.length by omega),
        List.getElem_append_left (show r < As.length by omega),
        List.take_append_of_le_length (Nat.le_of_lt hr)]
      exact this
    · obtain rfl : r = as.length := by omega
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_append_right (show bs.length ≤ as.length by omega),
        List.getElem_append_right (show As.length ≤ as.length by omega), List.take_left']
      simp only [hlen, hlen', Nat.sub_self, List.getElem_cons_zero]
      exact ha

/-- `VEnv.Ctx.SubstEq.ofGetElemDF`, without choice. -/
theorem SubstEq.ofGetElemDF' {Γ Δ : List VExpr} {σ σ' : Subst}
    (hσ : SubstEq Γ σ σ' Δ) :
    ∀ (n : Nat) {As as bs : List VExpr}, as.length = n → LModel.env.IsTele LModel.U Δ As →
    as.length = As.length → bs.length = As.length →
    (∀ r (h : r < as.length) (h' : r < bs.length) (h'' : r < As.length),
      Γ ⊢ as[r] ≡ bs[r] : As[r].subst (σ.consList (as.take r))) →
    SubstEq Γ (σ.consList as) (σ'.consList bs) (As.reverse ++ Δ)
  | 0, As, as, bs, hn, _, hlen, hlen', _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    obtain rfl := List.eq_nil_of_length_eq_zero hlen'
    exact hσ
  | n + 1, As, as, bs, hn, hAs, hlen, hlen', H => by
    rcases eq_nil_or_snoc as with rfl | ⟨as, a, rfl⟩
    · exact absurd hn.symm (Nat.succ_ne_zero _)
    rcases eq_nil_or_snoc As with rfl | ⟨As, A, rfl⟩
    · rw [List.length_append, List.length_singleton] at hlen; exact absurd hlen (Nat.succ_ne_zero _)
    rcases eq_nil_or_snoc bs with rfl | ⟨bs, b, rfl⟩
    · rw [List.length_append, List.length_singleton] at hlen'
      exact absurd hlen'.symm (Nat.succ_ne_zero _)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen hn hlen'
    obtain ⟨hAs', hA⟩ := VEnv.IsTele.append_inv hAs
    have ⟨_, hA⟩ : LModel.env.IsType LModel.U (As.reverse ++ Δ) A := by
      cases hA with | cons h _ => exact h
    rw [Subst.consList_concat, Subst.consList_concat, List.reverse_append]
    refine .cons (SubstEq.ofGetElemDF' hσ n hn hAs' hlen hlen' fun r h h' h'' => ?_) hA ?_
    · have := H r (by simp; omega) (by simp; omega) (by simp; omega)
      simp only [List.getElem_append_left h, List.getElem_append_left h',
        List.getElem_append_left h'', List.take_append_of_le_length (Nat.le_of_lt h)] at this
      exact this
    · have h1 := H as.length (by simp) (by simp; omega) (by simp; omega)
      have e1 : (as ++ [a])[as.length]'(by simp) = a := by simp
      have e2 : (As ++ [A])[as.length]'(by simp; omega) = A := by simp [hlen]
      have e2' : (bs ++ [b])[as.length]'(by simp; omega) = b := by simp [hlen, hlen']
      have e3 : (as ++ [a]).take as.length = as := by simp
      rw [e1, e2, e2', e3] at h1
      exact h1

theorem isTele_of_onCtx {U : Nat} {As : List VExpr} (h : OnCtx As.reverse (LModel.env.IsType U)) :
    LModel.env.IsTele U [] As := by
  refine VEnv.IsTele.of_getElem fun i hi => ?_
  have e : As = As.take i ++ As[i] :: As.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [e, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h
  simpa using (onCtx_append_right h).2

theorem ArgsEq.takeLen {Δ Q Rs p p' : List VExpr} (h : ArgsEq Δ (Q ++ Rs) p p') :
    ArgsEq Δ Q (p.take Q.length) (p'.take Q.length) := by
  obtain ⟨h1, h2, W⟩ := h
  simp only [List.length_append] at h1 h2
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  rw [← List.take_append_drop Q.length p, ← List.take_append_drop Q.length p',
    Subst.consList_append, Subst.consList_append, List.reverse_append] at W
  exact VEnv.Ctx.SubstEq.dropList (by simp; omega) (by simp; omega) W

/-- Arguments for a telescope `Bs` that begins with `Ps`, then arguments for fields `Fs` over
`Ps`: together they are arguments for `Bs` followed by the fields lifted over the rest of `Bs`. -/
theorem substEq_append_liftTele {Θ Bs Ps Fs as as' fs fs' : List VExpr} {k : Nat}
    (hk : Ps.length + k = Bs.length) (_hP : Bs.take Ps.length = Ps)
    (htele : LModel.env.IsTele LModel.U [] (Bs ++ liftTele k Fs))
    (has : as.length = Bs.length) (has' : as'.length = Bs.length)
    (hB : SubstEq Θ (Subst.dflt.consList as) (Subst.dflt.consList as') Bs.reverse)
    (hfs : fs.length = Fs.length) (hfs' : fs'.length = Fs.length)
    (hF : SubstEq Θ (Subst.dflt.consList (as.take Ps.length ++ fs))
      (Subst.dflt.consList (as'.take Ps.length ++ fs')) (Ps ++ Fs).reverse) :
    SubstEq Θ (Subst.dflt.consList (as ++ fs)) (Subst.dflt.consList (as' ++ fs'))
      (Bs ++ liftTele k Fs).reverse := by
  suffices H : SubstEq Θ (Subst.dflt.consList (as ++ fs)) (Subst.dflt.consList (as' ++ fs'))
      ((Bs ++ liftTele k Fs).reverse ++ []) by simpa using H
  refine SubstEq.ofGetElemDF' (Δ := []) (σ := Subst.dflt) (σ' := Subst.dflt) .nil _
    (as := as ++ fs) (bs := as' ++ fs') rfl htele (by simp [has, hfs]) (by simp [has', hfs'])
    fun r h h' h'' => ?_
  simp only [List.length_append] at h h' h''
  rcases Nat.lt_or_ge r Bs.length with hr | hr
  · have hB' := SubstEq.getElemDF' (Δ := []) (As := Bs) _ rfl
      (by rw [List.append_nil]; exact hB) has has' r
      (by omega) (by omega) hr
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left hr, List.take_append_of_le_length (by omega)]
    exact hB'
  · obtain ⟨i, rfl⟩ : ∃ i, r = Bs.length + i := ⟨r - Bs.length, by omega⟩
    have hi : i < Fs.length := by simp at h''; omega
    have hPa : Ps.length ≤ as.length := by omega
    have hF' : Θ ⊢ fs[i]'(by omega) ≡ fs'[i]'(by omega) :
        Fs[i].subst (Subst.dflt.consList (as.take Ps.length ++ fs.take i)) := by
      have := SubstEq.getElemDF' (Δ := []) (As := Ps ++ Fs)
        (as := as.take Ps.length ++ fs) (bs := as'.take Ps.length ++ fs') _ rfl
        (by rw [List.append_nil]; exact hF) (by simp; omega) (by simp; omega) (Ps.length + i)
        (by simp; omega) (by simp; omega) (by simp; omega)
      simpa [List.getElem_append_right, Nat.min_eq_left hPa, Nat.min_eq_left (show Ps.length ≤ as'.length by omega),
        List.take_append, List.take_take] using this
    have e : as ++ fs.take i = as.take Ps.length ++ as.drop Ps.length ++ fs.take i := by simp
    simp only [List.getElem_append_right (show as.length ≤ Bs.length + i by omega),
      List.getElem_append_right (show as'.length ≤ Bs.length + i by omega),
      List.getElem_append_right (show Bs.length ≤ Bs.length + i by omega), has, has',
      Nat.add_sub_cancel_left, VExpr.getElem_liftTele, Nat.zero_add, List.take_append,
      List.take_of_length_le (show as.length ≤ Bs.length + i by omega)]
    rw [e, VExpr.liftN_subst_consList_mid _ _ (by simp; omega) (by simp; omega)]
    exact hF'

theorem length_recBinders {d : VInductDecl} {ls : List VLevel} {v : VLevel} :
    (d.recBinders ls v).length = recNB d := by
  simp [VInductDecl.recBinders, recNB]; omega

theorem recBinders_take_params {d : VInductDecl} {ls : List VLevel} {v : VLevel} :
    (d.recBinders ls v).take d.params.length = d.params.map (·.instL ls) := by
  simp [VInductDecl.recBinders]

theorem iotaCtx_instL {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    (iotaCtx d c).map (·.instL ls) = (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) ++
      liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls)))) := by
  simp [iotaCtx, instL_liftTele, List.map_map, Function.comp_def, instL_instL]

theorem recArgTys_eq {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel} :
    recArgTys d j Tj ls = (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) ++
      (liftTele (d.allTypes.length + d.allCtors.length)
        (Tj.indices.map (·.instL d.recLevels)) ++
        [Tj.typeApp d.recLevels (bvars d.params.length (d.allTypes.length + d.allCtors.length +
          Tj.indices.length)) (bvars Tj.indices.length 0)]).map (·.instL ls) := by
  simp [recArgTys, recArgTys0]

theorem recNB_le {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel} :
    recNB d < (recArgTys d j Tj ls).length := by
  rw [recArgTys_eq]; simp [length_recBinders]

theorem CtorLabelEq.substEq_at {Δ : List VExpr} {cn cn' : Name} {ls ls' : List VLevel}
    {ps fs ps' fs' : List VExpr} {d t T c} (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs')
    (hc : CtorSpec cn d t T c) :
    SubstEq Δ (Subst.dflt.consList (ps ++ fs)) (Subst.dflt.consList (ps' ++ fs')) (ctorTele d c ls) := by
  obtain ⟨_, _, d', t', T', c', hc', _, _, _, _, _, _, _, W⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  exact W

/-- **The iota rule's stage along a full path is a typed substitution** into its binders: the
recursor's arguments before the indices, then the constructor's fields. -/
theorem RecSpecG.iotaStage_substEq {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) {Θ ts ts' fs fs' : List VExpr}
    (hts : ArgsEq Θ (recArgTys d j Tj ls) ts ts')
    (hfs : SubstEq Θ (Subst.dflt.consList (ts.take d.params.length ++ fs))
      (Subst.dflt.consList (ts'.take d.params.length ++ fs'))
      (ctorTele d c (d.recLevels.map (·.inst ls))))
    (hf : fs.length = c.fields.length) (hf' : fs'.length = c.fields.length) :
    SubstEq Θ (iotaStage d ts fs) (iotaStage d ts' fs') ((iotaCtx d c).map (·.instL ls)).reverse := by
  have hlt : recNB d < (recArgTys d j Tj ls).length := recNB_le
  have hB := (show ArgsEq Θ ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) ++ _) ts ts'
    from recArgTys_eq ▸ hts).takeLen
  have htele : LModel.env.IsTele LModel.U [] ((iotaCtx d c).map (·.instL ls)) := by
    simpa using (isTele_of_onCtx (hr.ctx hq)).instL hls
  rw [iotaCtx_instL] at htele ⊢
  have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
  have hBl := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have h1 := hts.1; have h2 := hts.2.1
  simp only [List.length_map, hBl] at hB
  refine substEq_append_liftTele (Ps := d.params.map (·.instL (d.recLevels.map (·.inst ls))))
    (by simp [hBl, recNB]; omega) ?_ htele (by simp [hBl]; omega) (by simp [hBl]; omega) hB.2.2
    (by simpa using hf) (by simpa using hf') ?_
  · rw [List.length_map, ← List.map_take, recBinders_take_params, List.map_map]
    simp [Function.comp_def, instL_instL]
  · simp only [List.length_map, List.take_take, Nat.min_eq_left hn]
    simpa [ctorTele, ctorArgTys, List.map_map, Function.comp_def] using hfs

/-- The labels along a path through a curried shape, no longer than the telescope, are typed
along it. -/
theorem CurriedI.follow_argsEq' {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Ts : List VExpr} (hTs : ⊢ Ts.reverse) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {path : List Nat} (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {p xs} {m : TShape},
      ArgsEq Δ Q p p → m.WF Δ → CurriedI out Δ p xs Rs m → ∀ {es}, m.follow path = some es →
      es.length ≤ Rs.length →
      ArgsEq Δ (Q ++ Rs.take es.length) (p ++ es.map (·.tm)) (p ++ es.map (·.tm))
  | [], _, _, _, _, _, _, hp, _, _, es, h, _ => by cases h; simpa using hp
  | i :: is, Rs, Q, hQ, p, xs, m, hp, hw, hc, es, h, hl => by
    cases he : m.entries[i]? with
    | none => simp [TShape.follow, he] at h
    | some e =>
      simp only [TShape.follow, he] at h
      obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.1 h
      have hmem := List.mem_of_getElem? he
      cases Rs with
      | nil => simp at hl
      | cons R Rs =>
        rcases hc with hb | ⟨n, A, g, rfl, hA, hg⟩
        · obtain ⟨k, x⟩ := m
          have : x = .bot := hb; subst this
          cases k <;> cases hmem
        simp only [TShape.entries, Shape.graph, List.mem_map] at hmem
        obtain ⟨e₀, he₀, rfl⟩ := hmem
        have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e₀ he₀
        obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
        have := follow_argsEq' hTs hΔ (path := is) Rs (Q ++ [R]) (by simp [← hQ])
          (hp.snoc hR (hA.defeqDF htm)) (m := e₀.out.T) hout (hg e₀ he₀) h'
          (by simp at hl; omega)
        simpa using this

theorem CtorLabelEq.lengths_at {Δ : List VExpr} {cn cn' : Name} {ls ls' : List VLevel}
    {ps fs ps' fs' : List VExpr} {d t T c} (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs')
    (hc : CtorSpec cn d t T c) :
    ps.length = d.params.length ∧ ps'.length = d.params.length ∧
      fs.length = c.fields.length ∧ fs'.length = c.fields.length := by
  obtain ⟨_, _, d', t', T', c', hc', _, _, _, h1, h2, h3, h4, _⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  exact ⟨h1, h2, h3, h4⟩

theorem RecSpecG.tele' {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) : ⊢ (recArgTys d j Tj ls).reverse := by
  have := hr.tele.instL hls; simpa [recArgTys, List.map_reverse] using this

theorem RecSpecG.ctx' {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) :
    ⊢ ((iotaCtx d c).map (·.instL ls)).reverse := by
  have := (hr.ctx hq).instL hls; simpa [List.map_reverse] using this

theorem RecSpecG.body' {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) :
    ∃ B, ((iotaCtx d c).map (·.instL ls)).reverse ⊢ (iotaBody d q c).instL ls : B := by
  obtain ⟨B, hB⟩ := hr.body hq
  have := hB.instL hls
  rw [List.map_reverse] at this
  exact ⟨_, this⟩

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpec rn d j Tj)
include hr

theorem RecSpec.iotaStage_substEq {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) {Θ ts ts' fs fs' : List VExpr}
    (hts : ArgsEq Θ (recArgTys d j Tj ls) ts ts')
    (hfs : SubstEq Θ (Subst.dflt.consList (ts.take d.params.length ++ fs))
      (Subst.dflt.consList (ts'.take d.params.length ++ fs'))
      (ctorTele d c (d.recLevels.map (·.inst ls))))
    (hf : fs.length = c.fields.length) (hf' : fs'.length = c.fields.length) :
    SubstEq Θ (iotaStage d ts fs) (iotaStage d ts' fs') ((iotaCtx d c).map (·.instL ls)).reverse :=
  RecSpecG.iotaStage_substEq (.inl hr) hls hq hts hfs hf hf'

theorem RecSpec.tele' {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) :
    ⊢ (recArgTys d j Tj ls).reverse := RecSpecG.tele' (.inl hr) hls

theorem RecSpec.ctx' {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) :
    ⊢ ((iotaCtx d c).map (·.instL ls)).reverse := RecSpecG.ctx' (.inl hr) hls hq

theorem RecSpec.body' {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) :
    ∃ B, ((iotaCtx d c).map (·.instL ls)).reverse ⊢ (iotaBody d q c).instL ls : B :=
  RecSpecG.body' (.inl hr) hls hq

end

theorem params_substEq {d : VInductDecl} {j : Nat} {Tj : VInductiveType}
    {ls : List VLevel} {Δ ts ts' : List VExpr} (hts : ArgsEq Δ (recArgTys d j Tj ls) ts ts') :
    SubstEq Δ (Subst.dflt.consList (ts.take d.params.length))
      (Subst.dflt.consList (ts'.take d.params.length))
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse := by
  have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
  have hlt := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hpre : ArgsEq Δ ((recArgTys d j Tj ls).take d.params.length) (ts.take d.params.length)
      (ts'.take d.params.length) := by
    have e : recArgTys d j Tj ls = (recArgTys d j Tj ls).take d.params.length ++
        (recArgTys d j Tj ls).drop d.params.length := (List.take_append_drop ..).symm
    have := (e ▸ hts).takeLen
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this
  have hPs : (recArgTys d j Tj ls).take d.params.length =
      d.params.map (·.instL (d.recLevels.map (·.inst ls))) := by
    rw [recArgTys_eq, List.take_append_of_le_length (by simp [length_recBinders]; omega),
      ← List.map_take, recBinders_take_params, List.map_map]
    simp [Function.comp_def, instL_instL]
  rw [hPs] at hpre
  exact hpre.2.2

theorem take_add' {α : Type _} : ∀ (l : List α) (i j : Nat),
    l.take (i + j) = l.take i ++ (l.drop i).take j
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: l, i + 1, j => by
    rw [show i + 1 + j = (i + j) + 1 by omega, List.take_succ_cons, take_add' l i j]; rfl

/-- Two lists of arguments for a telescope that agree on a prefix are related along it when each
later pair is a pair of proofs or related at its entry. -/
theorem tele_fields {Θ : List VExpr} (hΘ : ⊢ Θ) {As L L' : List VExpr} (np : Nat)
    (hl : L.length = As.length) (hl' : L'.length = As.length) (hnp : np ≤ As.length)
    (hW : SubstEq Θ (Subst.dflt.consList L) (Subst.dflt.consList L) As.reverse)
    (hW' : SubstEq Θ (Subst.dflt.consList L') (Subst.dflt.consList L') As.reverse)
    (hP : SubstEq Θ (Subst.dflt.consList (L.take np)) (Subst.dflt.consList (L'.take np))
      (As.take np).reverse)
    (hty : ∀ r (h : r < As.length), ∃ u, (As.take r).reverse ⊢ As[r] : .sort u)
    (hfield : ∀ r (h : r < As.length), np ≤ r →
      (As.take r).reverse ⊢ As[r] : .sort .zero ∨
      Θ ⊢ L[r]'(by omega) ≡ L'[r]'(by omega) : As[r].subst (Subst.dflt.consList (L.take r))) :
    SubstEq Θ (Subst.dflt.consList L) (Subst.dflt.consList L') As.reverse := by
  have key : ∀ n, n ≤ As.length → np ≤ n →
      SubstEq Θ (Subst.dflt.consList (L.take n)) (Subst.dflt.consList (L'.take n))
        (As.take n).reverse := by
    intro n hn hnpn
    induction n with
    | zero => obtain rfl : np = 0 := by omega
              exact hP
    | succ n ih =>
      rcases Nat.lt_or_ge n np with hlt | hge
      · obtain rfl : np = n + 1 := by omega
        exact hP
      have IH := ih (by omega) hge
      have hnA : n < As.length := by omega
      have e1 : L.take (n+1) = L.take n ++ [L[n]'(by omega)] := List.take_succ_eq_append_getElem _
      have e2 : L'.take (n+1) = L'.take n ++ [L'[n]'(by omega)] :=
        List.take_succ_eq_append_getElem _
      have e3 : As.take (n+1) = As.take n ++ [As[n]] := List.take_succ_eq_append_getElem _
      rw [e1, e2, e3, Subst.consList_concat, Subst.consList_concat, List.reverse_append]
      rcases hfield n hnA hge with hA | hdf
      · have h1 := SubstEq.getElemDF' (Δ := []) (As := As) _ rfl (by rw [List.append_nil]; exact hW)
          hl hl n (by omega) (by omega) hnA
        have h2 := SubstEq.getElemDF' (Δ := []) (As := As) _ rfl (by rw [List.append_nil]; exact hW')
          hl' hl' n (by omega) (by omega) hnA
        have hsub := hA.Lsubst' hΘ IH
        exact .cons IH hA (.proofIrrel (hA.Lsubst hΘ IH.left) h1 (hsub.symm.defeqDF h2))
      · obtain ⟨u, hA⟩ := hty n hnA
        exact .cons IH hA hdf
  have := key As.length (Nat.le_refl _) hnp
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
    List.take_of_length_le (Nat.le_refl _)] at this

theorem recArgTys_getElem_idx {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel}
    {i : Nat} (hi : i < Tj.indices.length) :
    (recArgTys d j Tj ls)[recNB d + i]'(by
      rw [recArgTys_eq]; simp [length_recBinders]; omega) =
      ((Tj.indices[i].instL (d.recLevels.map (·.inst ls))).liftN
        (d.allTypes.length + d.allCtors.length) i) := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have h1 : (recArgTys d j Tj ls)[recNB d + i]? = some
      ((Tj.indices[i].instL (d.recLevels.map (·.inst ls))).liftN
        (d.allTypes.length + d.allCtors.length) i) := by
    rw [recArgTys_eq, List.getElem?_append_right (by simp [hB]), List.map_append,
      List.getElem?_append_left (by simp [hB]; omega)]
    simp only [List.length_map, hB, Nat.add_sub_cancel_left, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa using hi), VExpr.getElem_liftTele]
    simp [instL_instL, instL_liftN]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)

/-- A substitution with each value instantiated at levels `ls`. -/
def _root_.Lean4Lean.VExpr.Subst.instL (σ : VExpr.Subst) (ls : List VLevel) : VExpr.Subst := fun i => (σ i).instL ls

omit [LModel] in
theorem _root_.Lean4Lean.VExpr.Subst.instL_lift (σ : VExpr.Subst) (ls : List VLevel) :
    (σ.lift).instL ls = (σ.instL ls).lift := by
  funext i; cases i <;> simp [VExpr.Subst.instL, VExpr.Subst.lift, VExpr.instL]

omit [LModel] in
theorem _root_.Lean4Lean.VExpr.Subst.instL_liftN (σ : VExpr.Subst) (ls : List VLevel) :
    ∀ k, (σ.liftN k).instL ls = (σ.instL ls).liftN k
  | 0 => rfl
  | k + 1 => by simp only [VExpr.Subst.liftN]; rw [VExpr.Subst.instL_lift, instL_liftN σ ls k]

omit [LModel] in
theorem _root_.Lean4Lean.VExpr.instL_subst' {ls : List VLevel} :
    ∀ {e : VExpr} {σ : VExpr.Subst}, (e.subst σ).instL ls = (e.instL ls).subst (σ.instL ls)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const .., _ => rfl
  | .app f a, _ => by simp [VExpr.instL, instL_subst' (e := f), instL_subst' (e := a)]
  | .lam A b, σ => by
    simp [VExpr.instL, VExpr.subst, instL_subst' (e := A), instL_subst' (e := b),
      VExpr.Subst.instL_lift]
  | .forallE A b, σ => by
    simp [VExpr.instL, VExpr.subst, instL_subst' (e := A), instL_subst' (e := b),
      VExpr.Subst.instL_lift]
  | .proj .., _ => by simp [VExpr.instL, instL_subst']

omit [LModel] in
theorem _root_.Lean4Lean.VExpr.Subst.instL_consList_dflt (ls : List VLevel) :
    ∀ L : List VExpr, (VExpr.Subst.dflt.consList L).instL ls =
      VExpr.Subst.dflt.consList (L.map (·.instL ls)) := by
  suffices ∀ (σ : VExpr.Subst) L, (σ.consList L).instL ls = (σ.instL ls).consList (L.map (·.instL ls)) by
    intro L; rw [this]; congr 1
  intro σ L
  induction L generalizing σ with
  | nil => rfl
  | cons a L ih =>
    simp only [VExpr.Subst.consList, List.map_cons]; rw [ih]; congr 1
    funext i; cases i <;> rfl

omit [LModel] in
theorem _root_.Lean4Lean.VExpr.Subst.dflt_consList_comp (σ : Subst) (L : List VExpr) :
    (Subst.dflt.consList L).comp σ = Subst.dflt.consList (L.map (·.subst σ)) := by
  rw [Subst.comp_consList]; rfl

theorem length_recArgTys' {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel} :
    (recArgTys d j Tj ls).length = recNB d + Tj.indices.length + 1 := by
  rw [recArgTys_eq]; simp [length_recBinders]; omega

omit [LModel] in
theorem liftN_subst_consList_mid (σ : Subst) (mid X : List VExpr) (e : VExpr) :
    (e.liftN mid.length X.length).subst ((σ.consList mid).consList X) =
      e.subst (σ.consList X) := by
  rw [← lift'_consN_skipN, subst_lift']; congr 1; funext v
  simp only [Subst.lift_l, Lift.liftVar_consN_skipN, liftVar]
  split <;> rename_i h
  · rw [Subst.consList_lt _ _ _ h, Subst.consList_lt _ _ _ h]
  · obtain ⟨w, rfl⟩ : ∃ w, v = w + X.length := ⟨v - X.length, by omega⟩
    rw [show mid.length + (w + X.length) = (w + mid.length) + X.length by omega,
      Subst.consList_ge, Subst.consList_ge, Subst.consList_ge]

/-- A constructor's index labels at its parameters and fields, equal at their entries to the
recursor's index labels, relate the recursor's arguments before its indices extended by them to
the recursor's arguments. -/
theorem idxLabels_substEq {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {Θ : List VExpr} (hΘ : ⊢ Θ) {ts : List VExpr}
    (hts : ArgsEq Θ (recArgTys d j Tj ls) ts ts) (X : List VExpr)
    (hXl : X.length ≤ Tj.indices.length)
    (hX : ∀ i' (h : i' < X.length) b, ts[recNB d + i']? = some b →
      Θ ⊢ X[i'] ≡ b : (teleEntry (recArgTys d j Tj ls) (recNB d + i')).subst
        (Subst.dflt.consList (ts.take (recNB d + i')))) :
    ∀ n, n ≤ X.length →
      SubstEq Θ (Subst.dflt.consList (ts.take (recNB d) ++ X.take n))
        (Subst.dflt.consList (ts.take (recNB d + n))) (teleCtx (recArgTys d j Tj ls) (recNB d + n))
  | 0, _ => by
    have := (show ArgsEq Θ ((recArgTys d j Tj ls).take (recNB d) ++
        (recArgTys d j Tj ls).drop (recNB d)) ts ts by rw [List.take_append_drop]; exact hts).takeLen
    rw [List.length_take, Nat.min_eq_left (by rw [length_recArgTys']; omega)] at this
    simpa [teleCtx] using this.2.2
  | n + 1, hn => by
    have IH := idxLabels_substEq hr hls hΘ hts X hXl hX n (by omega)
    have hlen : recNB d + n < (recArgTys d j Tj ls).length := by rw [length_recArgTys']; omega
    have htl : recNB d + n < ts.length := by rw [hts.1]; exact hlen
    have e1 : X.take (n + 1) = X.take n ++ [X[n]'(by omega)] := List.take_succ_eq_append_getElem _
    have e2 : ts.take (recNB d + (n + 1)) = ts.take (recNB d + n) ++ [ts[recNB d + n]] := by
      rw [← Nat.add_assoc]; exact List.take_succ_eq_append_getElem _
    have e3 : teleCtx (recArgTys d j Tj ls) (recNB d + (n + 1)) =
        (recArgTys d j Tj ls)[recNB d + n] :: teleCtx (recArgTys d j Tj ls) (recNB d + n) := by
      simp only [teleCtx]; rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hlen]; simp
    rw [e1, e2, e3, ← List.append_assoc, Subst.consList_concat, Subst.consList_concat]
    have hTs := hr.tele' hls
    have eT := List.take_append_drop (recNB d + n) (recArgTys d j Tj ls)
    rw [List.drop_eq_getElem_cons hlen] at eT
    rw [← eT] at hTs
    obtain ⟨u, hA⟩ := tele_entry hTs
    have hd := hX n (by omega) _ (List.getElem?_eq_getElem htl)
    have hte : teleEntry (recArgTys d j Tj ls) (recNB d + n) = (recArgTys d j Tj ls)[recNB d + n] := by
      simp [teleEntry, List.getElem?_eq_getElem hlen]
    rw [hte] at hd
    have hsub := hA.Lsubst' hΘ IH
    exact .cons (by simpa [Subst.tail] using IH) hA (by simpa [Subst.tail] using hsub.symm.defeqDF hd)

/-- `FieldKind`'s typing of an index field, at levels. -/
theorem fieldKind_instL {d : VInductDecl} {Tj : VInductiveType} {c : VConstructor} {k i : Nat}
    {f : VField} {u : VLevel} {L : List VLevel} (hL : ∀ l ∈ L, l.WF LModel.U)
    (D : LModel.env.IsDefEq d.uvars (d.params ++ c.fields.map (·.type)).reverse
        (f.type.liftN (c.fields.length - k))
        ((teleEntry (d.params ++ Tj.indices) (d.params.length + i)).subst
          (Subst.dflt.consList ((VExpr.bvars d.params.length c.fields.length ++ c.indices).take
            (d.params.length + i))))
        (.sort u)) :
    ctorTele d c L ⊢ (f.type.instL L).liftN (c.fields.length - k) ≡
      (teleEntry (indArgTys d Tj L) (d.params.length + i)).subst
        (Subst.dflt.consList ((ctorResArgs d c L).take (d.params.length + i))) : .sort (u.inst L) := by
  have := D.instL hL
  rw [VExpr.instL_subst', VExpr.Subst.instL_consList_dflt] at this
  have e1 : (teleEntry (d.params ++ Tj.indices) (d.params.length + i)).instL L =
      teleEntry (indArgTys d Tj L) (d.params.length + i) := by
    simp only [teleEntry, indArgTys, List.getElem?_map]
    cases (d.params ++ Tj.indices)[d.params.length + i]? <;> rfl
  have e2 : ((VExpr.bvars d.params.length c.fields.length ++ c.indices).take
      (d.params.length + i)).map (·.instL L) =
      (ctorResArgs d c L).take (d.params.length + i) := by
    simp [ctorResArgs, List.map_take, instL_bvars]
  rw [e1, e2] at this
  simpa [ctorTele_eq, List.map_reverse, instL_liftN, VExpr.instL] using this

/-- A constructor's index's type at labels typed along its telescope whose index labels are the
recursor's is the recursor's index entry at the recursor's arguments. -/
theorem idxTy_conv {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {c : VConstructor} {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts fs : List VExpr} (hts : ArgsEq Θ (recArgTys d j Tj ls) ts ts)
    (hfl : fs.length = c.fields.length)
    (hlab : ∀ i a b, c.indices[i]? = some a → ts[recNB d + i]? = some b →
      Θ ⊢ (a.instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (ts.take d.params.length ++ fs)) ≡ b :
        (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
          (Subst.dflt.consList (ts.take (recNB d + i))))
    {i : Nat} (hiI : i < c.indices.length) (hiT : i < Tj.indices.length) :
    ∃ u, Θ ⊢ ((teleEntry (indArgTys d Tj (d.recLevels.map (·.inst ls))) (d.params.length + i)).subst
        (Subst.dflt.consList ((ctorResArgs d c (d.recLevels.map (·.inst ls))).take
          (d.params.length + i)))).subst (Subst.dflt.consList (ts.take d.params.length ++ fs)) ≡
      (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
        (Subst.dflt.consList (ts.take (recNB d + i))) : .sort u := by
  have hlt := length_recArgTys' (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hNB : recNB d = d.params.length + d.allTypes.length + d.allCtors.length := rfl
  have htl : (ts.take d.params.length).length = d.params.length := by
    rw [List.length_take, hts.1]; omega
  -- the constructor's index labels
  let X := ((c.indices.take i).map (·.instL (d.recLevels.map (·.inst ls)))).map
    (·.subst (Subst.dflt.consList (ts.take d.params.length ++ fs)))
  have hXl : X.length = i := by simp [X]; omega
  have eR : ((teleEntry (indArgTys d Tj (d.recLevels.map (·.inst ls))) (d.params.length + i)).subst
      (Subst.dflt.consList ((ctorResArgs d c (d.recLevels.map (·.inst ls))).take
        (d.params.length + i)))).subst (Subst.dflt.consList (ts.take d.params.length ++ fs)) =
      ((teleEntry (recArgTys d j Tj ls) (recNB d + i))).subst
        (Subst.dflt.consList (ts.take (recNB d) ++ X)) := by
    rw [subst_subst, Subst.dflt_consList_comp]
    have hI : teleEntry (indArgTys d Tj (d.recLevels.map (·.inst ls))) (d.params.length + i) =
        Tj.indices[i].instL (d.recLevels.map (·.inst ls)) := by
      simp [teleEntry, indArgTys, List.getElem?_append_right, List.getElem?_eq_getElem hiT]
    have hR : teleEntry (recArgTys d j Tj ls) (recNB d + i) =
        (Tj.indices[i].instL (d.recLevels.map (·.inst ls))).liftN
          (d.allTypes.length + d.allCtors.length) i := by
      have hl' : recNB d + i < (recArgTys d j Tj ls).length := by omega
      have := recArgTys_getElem_idx (d := d) (j := j) (ls := ls) hiT
      rw [teleEntry, List.getElem?_eq_getElem hl', Option.getD_some, this]
    have hres : ((ctorResArgs d c (d.recLevels.map (·.inst ls))).take (d.params.length + i)).map
        (·.subst (Subst.dflt.consList (ts.take d.params.length ++ fs))) =
        ts.take d.params.length ++ X := by
      simp only [ctorResArgs, List.take_append, List.take_of_length_le (by simp [bvars] :
        (bvars d.params.length c.fields.length).length ≤ d.params.length + i), List.map_append]
      congr 1
      · rw [Subst.consList_append, show c.fields.length = fs.length from hfl.symm]
        have := subst_bvars_consList_ge (Subst.dflt.consList (ts.take d.params.length)) fs
          d.params.length 0
        rw [Nat.zero_add] at this
        rw [this]
        simpa [htl] using subst_bvars_consList (Subst.dflt) (ts.take d.params.length)
      · simp [X, bvars, List.map_take]
    rw [hres, hI, hR]
    have hmid : ts.take (recNB d) = ts.take d.params.length ++
        (ts.drop d.params.length).take (d.allTypes.length + d.allCtors.length) := by
      rw [show recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) by
        simp [recNB]; omega, take_add']
    have hml : ((ts.drop d.params.length).take (d.allTypes.length + d.allCtors.length)).length =
        d.allTypes.length + d.allCtors.length := by
      simp; rw [hts.1]; omega
    rw [hmid, List.append_assoc, Subst.consList_append, Subst.consList_append,
      Subst.consList_append]
    have := liftN_subst_consList_mid (Subst.dflt.consList (ts.take d.params.length))
      ((ts.drop d.params.length).take (d.allTypes.length + d.allCtors.length)) X
      (Tj.indices[i].instL (d.recLevels.map (·.inst ls)))
    rw [hml, hXl] at this
    rw [this]
  -- the constructor's index labels are the recursor's
  have hS := idxLabels_substEq hr hls hΘ hts X (by omega) (fun i' h b hb => by
      have hi' : i' < c.indices.length := by have : i' < i := hXl ▸ h; omega
      have := hlab i' _ b (List.getElem?_eq_getElem hi') hb
      simpa [X, List.getElem_take] using this) i (by omega)
  rw [List.take_of_length_le (l := X) (by omega)] at hS
  have hlen : recNB d + i < (recArgTys d j Tj ls).length := by omega
  have hTs := hr.tele' hls
  have eT := List.take_append_drop (recNB d + i) (recArgTys d j Tj ls)
  rw [List.drop_eq_getElem_cons hlen] at eT
  rw [← eT] at hTs
  obtain ⟨u', hA⟩ := tele_entry hTs
  have hte : teleEntry (recArgTys d j Tj ls) (recNB d + i) = (recArgTys d j Tj ls)[recNB d + i] := by
    simp [teleEntry, List.getElem?_eq_getElem hlen]
  rw [← hte] at hA
  rw [eR]
  exact ⟨u', hA.Lsubst' hΘ hS⟩

/-- A constructor's field that is an index has, at labels typed along the constructor's telescope
whose index labels are the recursor's, the recursor's index entry at the recursor's arguments as
its type. -/
theorem fieldTy_idx {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {c : VConstructor} {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts fs : List VExpr} (hts : ArgsEq Θ (recArgTys d j Tj ls) ts ts)
    (hfl : fs.length = c.fields.length)
    (hW : SubstEq Θ (Subst.dflt.consList (ts.take d.params.length ++ fs))
      (Subst.dflt.consList (ts.take d.params.length ++ fs)) (ctorTele d c (d.recLevels.map (·.inst ls))))
    (hlab : ∀ i a b, c.indices[i]? = some a → ts[recNB d + i]? = some b →
      Θ ⊢ (a.instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (ts.take d.params.length ++ fs)) ≡ b :
        (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
          (Subst.dflt.consList (ts.take (recNB d + i))))
    {k i : Nat} {f : VField} {u : VLevel} (_hk : k ≤ c.fields.length)
    (hiI : i < c.indices.length) (hiT : i < Tj.indices.length)
    (D : ctorTele d c (d.recLevels.map (·.inst ls)) ⊢
        (f.type.instL (d.recLevels.map (·.inst ls))).liftN (c.fields.length - k) ≡
        (teleEntry (indArgTys d Tj (d.recLevels.map (·.inst ls))) (d.params.length + i)).subst
          (Subst.dflt.consList ((ctorResArgs d c (d.recLevels.map (·.inst ls))).take
            (d.params.length + i))) : .sort u) {a b : VExpr}
    (hab : Θ ⊢ a ≡ b : (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
        (Subst.dflt.consList (ts.take (recNB d + i)))) :
    Θ ⊢ a ≡ b : (f.type.instL (d.recLevels.map (·.inst ls))).subst
        (Subst.dflt.consList (ts.take d.params.length ++ fs.take k)) := by
  have S1 := D.Lsubst' hΘ hW
  have eL : ((f.type.instL (d.recLevels.map (·.inst ls))).liftN (c.fields.length - k)).subst
      (Subst.dflt.consList (ts.take d.params.length ++ fs)) =
      (f.type.instL (d.recLevels.map (·.inst ls))).subst
        (Subst.dflt.consList (ts.take d.params.length ++ fs.take k)) := by
    conv => lhs; rw [← List.take_append_drop k fs, ← List.append_assoc, Subst.consList_append]
    have := liftN_subst_consList (Subst.dflt.consList (ts.take d.params.length ++ fs.take k))
      (fs.drop k) (f.type.instL (d.recLevels.map (·.inst ls)))
    rwa [List.length_drop, hfl] at this
  rw [eL] at S1
  obtain ⟨_, hsub⟩ := idxTy_conv hr hls hΘ hts hfl hlab hiI hiT
  exact S1.symm.defeqDF (hsub.symm.defeqDF hab)

/-- A constructor's index, typed along its telescope at its entry in the type former's. -/
theorem CtorSpec.index_typed {cn d t T c} (hc : CtorSpec cn d t T c) {L : List VLevel}
    (hL : ∀ l ∈ L, l.WF LModel.U) (hlen : L.length = d.uvars) {i : Nat} {a : VExpr}
    (ha : c.indices[i]? = some a) :
    ctorTele d c L ⊢ a.instL L : (teleEntry (indArgTys d T L) (d.params.length + i)).subst
      (Subst.dflt.consList ((ctorResArgs d c L).take (d.params.length + i))) := by
  have hres := hc.1.res hL hlen
  have hiI : i < c.indices.length := (List.getElem?_eq_some_iff.1 ha).1
  have hrl : (ctorResArgs d c L).length = (indTele d T L).length := by
    simp [ctorResArgs, indTele, bvars, hc.1.indLen]; omega
  have hty := SubstEq.getElemDF' (Δ := []) (As := (indTele d T L).reverse) _ rfl
    (by simpa using hres) (by simpa using hrl) (by simpa using hrl) (d.params.length + i)
    (by simp [ctorResArgs, bvars]; omega) (by simp [ctorResArgs, bvars]; omega)
    (by simp [indTele, ← hc.1.indLen]; omega)
  have ea : (ctorResArgs d c L)[d.params.length + i]'(by simp [ctorResArgs, bvars]; omega) =
      a.instL L := by
    simp [ctorResArgs, List.getElem_append_right, bvars, Option.some.inj
      ((List.getElem?_eq_getElem hiI).symm.trans ha)]
  rw [ea] at hty
  have e : (indTele d T L).reverse[d.params.length + i]'(by simp [indTele, ← hc.1.indLen]; omega) =
      teleEntry (indArgTys d T L) (d.params.length + i) := by
    simp [indTele, indArgTys, teleEntry, List.getElem?_append_right, List.map_append,
      List.getElem?_eq_getElem (show i < T.indices.length by rw [← hc.1.indLen]; exact hiI)]
  rw [e] at hty
  exact hty

/-- **Parameter and field labels at related arguments are related** when each field is a proof
at the constructor's levels, or is an index whose labels are the arguments'. -/
theorem ctorTele_fields {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) {Θ : List VExpr} (hΘ : ⊢ Θ) {ts ts' fs fs' : List VExpr}
    (hts : ArgsEq Θ (recArgTys d j Tj ls) ts ts')
    (hkind : ∀ (k : Nat) (f : VField), c.fields[k]? = some f → FieldKind d Tj ls c k f)
    (hfl : fs.length = c.fields.length) (hfl' : fs'.length = c.fields.length)
    (hW : SubstEq Θ (Subst.dflt.consList (ts.take d.params.length ++ fs))
      (Subst.dflt.consList (ts.take d.params.length ++ fs)) (ctorTele d c (d.recLevels.map (·.inst ls))))
    (hW' : SubstEq Θ (Subst.dflt.consList (ts'.take d.params.length ++ fs'))
      (Subst.dflt.consList (ts'.take d.params.length ++ fs'))
      (ctorTele d c (d.recLevels.map (·.inst ls))))
    (hlab : ∀ i a b, c.indices[i]? = some a → ts[recNB d + i]? = some b →
      Θ ⊢ (a.instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (ts.take d.params.length ++ fs)) ≡ b :
        (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
          (Subst.dflt.consList (ts.take (recNB d + i))))
    (hlab' : ∀ i a b, c.indices[i]? = some a → ts'[recNB d + i]? = some b →
      Θ ⊢ (a.instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (ts'.take d.params.length ++ fs')) ≡ b :
        (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
          (Subst.dflt.consList (ts'.take (recNB d + i)))) :
    SubstEq Θ (Subst.dflt.consList (ts.take d.params.length ++ fs))
      (Subst.dflt.consList (ts'.take d.params.length ++ fs'))
      (ctorTele d c (d.recLevels.map (·.inst ls))) := by
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hc := hr.1.ctors hq
  have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
  have hlt := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have htl : (ts.take d.params.length).length = d.params.length := by
    rw [List.length_take, hts.1]; omega
  have htl' : (ts'.take d.params.length).length = d.params.length := by
    rw [List.length_take, hts.2.1]; omega
  have hct : ctorTele d c (d.recLevels.map (·.inst ls)) =
      (ctorArgTys d c (d.recLevels.map (·.inst ls))).reverse := rfl
  have htele : ⊢ (ctorArgTys d c (d.recLevels.map (·.inst ls))).reverse := by
    rw [← hct]; exact hc.tele' hlsR
  rw [hct] at hW hW' ⊢
  refine tele_fields hΘ d.params.length (by simp [htl, hfl]) (by simp [htl', hfl'])
    (by simp) hW hW' ?_ (fun r hrl => ?_) fun r hrl hge => ?_
  · rw [List.take_left' htl, List.take_left' htl']
    have e : (ctorArgTys d c (d.recLevels.map (·.inst ls))).take d.params.length =
        d.params.map (·.instL (d.recLevels.map (·.inst ls))) := by
      simp [ctorArgTys, List.map_append]
    rw [e]; exact params_substEq hts
  · have e := List.take_append_drop r (ctorArgTys d c (d.recLevels.map (·.inst ls)))
    rw [List.drop_eq_getElem_cons hrl] at e
    rw [← e] at htele
    exact tele_entry htele
  obtain ⟨k, rfl⟩ : ∃ k, r = d.params.length + k := ⟨r - d.params.length, by omega⟩
  have hk : k < c.fields.length := by simp at hrl; omega
  have hf : c.fields[k]? = some c.fields[k] := List.getElem?_eq_getElem hk
  have e1 : (ctorArgTys d c (d.recLevels.map (·.inst ls)))[d.params.length + k] =
      c.fields[k].type.instL (d.recLevels.map (·.inst ls)) := by
    simp [ctorArgTys, List.getElem_append_right]
  rcases hkind k _ hf with hprop | ⟨i, u, hi, D0⟩
  · left
    have hty := (hr.1.fieldTy hq hf).instL hlsR
    have hsort := VEnv.IsDefEq.sortDF (env := LModel.env) (uvars := LModel.U)
      (Γ := ((ctorArgTys d c (d.recLevels.map (·.inst ls))).take (d.params.length + k)).reverse)
      (VLevel.WF.inst hlsR) (l' := .zero) trivial hprop
    have e2 : ((ctorArgTys d c (d.recLevels.map (·.inst ls))).take (d.params.length + k)).reverse =
        (teleCtx (d.params ++ c.fields.map (·.type)) (d.params.length + k)).map
          (·.instL (d.recLevels.map (·.inst ls))) := by
      simp [teleCtx, ctorArgTys, List.map_reverse, List.map_take]
    rw [e1]
    rw [← e2] at hty
    exact hsort.defeqDF hty
  · right
    have hiI : i < c.indices.length := (List.getElem?_eq_some_iff.1 (idxOfBVar_spec hi)).1
    have hiT : i < Tj.indices.length := by rw [← hc.1.indLen]; exact hiI
    have hiR : recNB d + i < ts.length := by
      rw [hts.1, recArgTys_eq]; simp [length_recBinders]; omega
    have hiR' : recNB d + i < ts'.length := by
      rw [hts.2.1, recArgTys_eq]; simp [length_recBinders]; omega
    have hRl : recNB d + i < (recArgTys d j Tj ls).length := by rw [← hts.1]; exact hiR
    have hdf := SubstEq.getElemDF' (Δ := []) (As := recArgTys d j Tj ls) _ rfl
      (by rw [List.append_nil]; exact hts.2.2) hts.1 hts.2.1 (recNB d + i) hiR hiR' hRl
    have hfk' : k < fs.length := by omega
    have hfk'' : k < fs'.length := by omega
    have hL1 : (ts.take d.params.length ++ fs)[d.params.length + k]'(by simp [htl, hfl]; omega) =
        fs[k] := by
      rw [List.getElem_append_right (by simp [htl])]; simp only [htl, Nat.add_sub_cancel_left]
    have hL2 : (ts'.take d.params.length ++ fs')[d.params.length + k]'(by simp [htl', hfl']; omega) =
        fs'[k] := by
      rw [List.getElem_append_right (by simp [htl'])]; simp only [htl', Nat.add_sub_cancel_left]
    have hte : teleEntry (recArgTys d j Tj ls) (recNB d + i) = (recArgTys d j Tj ls)[recNB d + i] := by
      simp [teleEntry, List.getElem?_eq_getElem hRl]
    -- the field's label is the index's
    have hfield : ∀ {us gs : List VExpr} (hu : (us.take d.params.length).length = d.params.length)
        (hg : k < gs.length), gs.length = c.fields.length →
        ((VExpr.bvar (c.fields.length - 1 - k)).instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (us.take d.params.length ++ gs)) = gs[k] := by
      intro us gs hu hg hgl
      simp only [VExpr.instL, subst_bvar]
      rw [Subst.consList_lt _ _ _ (by simp; omega)]
      simp only [List.reverse_append]
      rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      congr 1; omega
    have h1 := hlab i _ _ (idxOfBVar_spec hi) (List.getElem?_eq_getElem hiR)
    have h2 := hlab' i _ _ (idxOfBVar_spec hi) (List.getElem?_eq_getElem hiR')
    rw [hfield htl hfk' hfl] at h1
    rw [hfield htl' hfk'' hfl'] at h2
    rw [hte] at h1 h2
    have hTs := hr.tele' hls
    have eT := List.take_append_drop (recNB d + i) (recArgTys d j Tj ls)
    rw [List.drop_eq_getElem_cons hRl] at eT
    have hTT := hTs; rw [← eT] at hTT
    obtain ⟨u', hTu⟩ := tele_entry hTT
    have hpre := (show ArgsEq Θ ((recArgTys d j Tj ls).take (recNB d + i) ++
        (recArgTys d j Tj ls).drop (recNB d + i)) ts ts' by
      rw [List.take_append_drop]; exact hts).takeLen
    rw [List.length_take, Nat.min_eq_left (by omega)] at hpre
    have hTeq := hTu.Lsubst' hΘ hpre.2.2
    have h3 := (h1.trans hdf).trans (hTeq.symm.defeqDF h2.symm)
    rw [hL1, hL2, e1]
    have hTake : (ts.take d.params.length ++ fs).take (d.params.length + k) =
        ts.take d.params.length ++ fs.take k := by
      rw [List.take_append, List.take_of_length_le (by simp [htl]), htl, Nat.add_sub_cancel_left]
    rw [hTake]
    rw [← hte] at h3
    exact fieldTy_idx hr hls hΘ ⟨hts.1, hts.1, hts.2.2.left⟩ hfl hW hlab (by omega) hiI hiT
      (fieldKind_instL hlsR D0) h3

/-! ### Constructor labels at a recursor's head -/

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpecG rn d j Tj)
include hr

/-- At a recursor's head, two constructor labels at related parameters relate their field labels
along the constructor's telescope. -/
theorem RecSpecG.lab_pair {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ps₁ ps₂ fs₁ fs₂ : List VExpr}
    (hp₁ : ps₁.length = d.params.length) (hp₂ : ps₂.length = d.params.length)
    (hps : SubstEq Θ (Subst.dflt.consList ps₁) (Subst.dflt.consList ps₂)
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse)
    (h : CtorLabelEq Θ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) ps₁) fs₁ c.name
      (headLvls Tj (d.recLevels.map (·.inst ls))) (headPs Tj (d.recLevels.map (·.inst ls)) ps₂)
      fs₂) :
    fs₁.length = c.fields.length ∧ fs₂.length = c.fields.length ∧
      SubstEq Θ (Subst.dflt.consList (ps₁ ++ fs₁)) (Subst.dflt.consList (ps₂ ++ fs₂))
        (ctorTele d c (d.recLevels.map (·.inst ls))) := by
  rcases hr with hr | hr
  · rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested,
      headPs_of_none hr.1.nested] at h
    have hc := hr.1.ctors hq
    obtain ⟨-, -, hf1, hf2⟩ := h.lengths_at hc
    exact ⟨hf1, hf2, h.substEq_at hc⟩
  · exact (hr.1.lab hq hls hΘ hp₁ hp₂ hps).1 h

/-- Conversely, field labels related along the constructor's telescope give related constructor
labels at the head. -/
theorem RecSpecG.lab_mk {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ps₁ ps₂ fs₁ fs₂ : List VExpr}
    (hp₁ : ps₁.length = d.params.length) (hp₂ : ps₂.length = d.params.length)
    (hps : SubstEq Θ (Subst.dflt.consList ps₁) (Subst.dflt.consList ps₂)
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse)
    (hf₁ : fs₁.length = c.fields.length) (hf₂ : fs₂.length = c.fields.length)
    (W : SubstEq Θ (Subst.dflt.consList (ps₁ ++ fs₁)) (Subst.dflt.consList (ps₂ ++ fs₂))
        (ctorTele d c (d.recLevels.map (·.inst ls)))) :
    CtorLabelEq Θ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) ps₁) fs₁ c.name
      (headLvls Tj (d.recLevels.map (·.inst ls))) (headPs Tj (d.recLevels.map (·.inst ls)) ps₂)
      fs₂ := by
  rcases hr with hr | hr
  · rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested,
      headPs_of_none hr.1.nested]
    have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
    exact ⟨rfl, forall₂_equiv_refl _, d, j, Tj, c, hr.1.ctors hq, hlsR, hlsR,
      by simp [VInductDecl.recLevels_length], hp₁, hp₂, hf₁, hf₂, W⟩
  · exact (hr.1.lab hq hls hΘ hp₁ hp₂ hps).2 ⟨hf₁, hf₂, W⟩

/-- Two constructors of the recursor's type with the same name are the same. -/
theorem RecSpecG.name_inj {q q' : Nat} {c c' : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hq' : d.allCtors[q']? = some (j, c'))
    (h : c.name = c'.name) : q = q' ∧ c = c' := by
  rcases hr with hr | hr
  · have hc := hr.1.ctors hq
    have hc' := hr.1.ctors hq'
    rw [← h] at hc'
    obtain ⟨-, -, -, rfl⟩ := hc.unique hc'
    exact ⟨hr.1.nodup hq hq', rfl⟩
  · exact hr.1.nodup hq hq' h

/-- At a proposition instance, the recursor is of a block's own type. -/
theorem RecSpecG.own_of_rel {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = false) :
    RecSpec rn d j Tj := by
  rcases hr with hr | hr
  · exact hr
  · rw [hr.1.rel hls] at hrel; cases hrel

end

/-- **The iota rule's stage at a recursor's full path is typed.** -/
theorem RecWitness.stage_substEq {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {Δ : List VExpr} (hΔ : ⊢ Δ) {ts : List VExpr}
    {xs : List TShape} {q c fs} (hts : ArgsEq Δ (recArgTys d j Tj ls) ts ts)
    (W : RecWitness Δ d j Tj ls ts xs q c fs) :
    SubstEq Δ (iotaStage d ts fs) (iotaStage d ts fs) ((iotaCtx d c).map (·.instL ls)).reverse := by
  obtain ⟨hq, ⟨-, -, k, lsc, psc, fl, fv, _, hl⟩ | ⟨-, -, -, hfl, hW, -⟩ | ⟨-, -, -, e, -, hl⟩⟩ := W
  rotate_right
  · have hl' := (hl.symm hΔ).refl_l
    have hp := params_substEq hts
    have hlp : (ts.take d.params.length).length = d.params.length := by
      have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
      rw [List.length_take, hts.1]; simp [recNB] at this ⊢; omega
    obtain ⟨hf, -, W'⟩ := hr.lab_pair hls hq hΔ hlp hlp hp.left hl'
    exact hr.iotaStage_substEq hls hq hts W' hf hf
  · have hl' := (hl.symm hΔ).refl_l
    have hp := params_substEq hts
    have hlp : (ts.take d.params.length).length = d.params.length := by
      have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
      rw [List.length_take, hts.1]; simp [recNB] at this ⊢; omega
    obtain ⟨hf, -, W'⟩ := hr.lab_pair hls hq hΔ hlp hlp hp.left hl'
    exact hr.iotaStage_substEq hls hq hts W' hf hf
  · exact hr.iotaStage_substEq hls hq hts hW hfl hfl

theorem TShape.Compat.ctor_inv {Δ : List VExpr} {k k' : Nat} {cn cn' : Name}
    {ls ls' : List VLevel} {ps fl ps' fl' : List VExpr} {fv : List (Shape k)} {fv' : List (Shape k')}
    (h : TShape.Compat Δ (Shape.T (n := k+1) (.ctor cn ls ps fl fv))
      (Shape.T (n := k'+1) (.ctor cn' ls' ps' fl' fv'))) :
    CtorLabelEq Δ cn ls ps fl cn' ls' ps' fl' ∧
      List.Forall₂ (TShape.Compat Δ) (fv.map (·.T)) (fv'.map (·.T)) := by
  have h' := (TShape.Compat.def (k := max k k' + 1)
    (Nat.succ_le_succ (Nat.le_max_left ..)) (Nat.succ_le_succ (Nat.le_max_right ..))).1 h
  obtain ⟨hl, hf⟩ := h'
  refine ⟨hl, ?_⟩
  have hf' := Forall₂.map_iff.1 hf
  refine Forall₂.map_iff.2 (Forall₂.imp hf' fun x _ y _ hxy => ?_)
  exact (TShape.Compat.def (k := max k k') (Nat.le_max_left ..) (Nat.le_max_right ..)).2 hxy

theorem Forall₂.getLast_getD {α β : Type _} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → R (l.getLast?.getD a) (l'.getLast?.getD b)
  | _, _, .nil => hab
  | _, _, .cons h .nil => by simpa using h
  | _, _, .cons _ (.cons h t) => by
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact getLast_getD hab (.cons h t)

theorem Valuation.ofList_wf {Δ Γ : List VExpr} {xs : List TShape} (h : ∀ x ∈ xs, x.WF Δ) :
    (Valuation.ofList xs).WF Δ Γ := by
  intro i _ _
  simp only [Valuation.ofList]
  cases hx : xs.reverse[i]? with
  | none => exact TShape.WF.bot (n := 0)
  | some x => exact h x (List.mem_reverse.1 (List.mem_of_getElem? hx))

/-! ## The recursor clause's premises -/

/-- The premises of `Interp.recConst` about the curried shape `cs` and its witnesses. -/
structure RecData (Δ : List VExpr) (rn : Name) (d : VInductDecl) (j : Nat) (Tj : VInductiveType)
    (ls : List VLevel) (cs : TShape) (dom dcod : List Nat → TShape) (wq : List Nat → Nat)
    (wc : List Nat → VConstructor) (wfs : List Nat → List VExpr) : Prop where
  curried : CurriedI (fun _ _ _ _ => True) Δ [] [] (recArgTys d j Tj ls) cs
  wf : cs.WF Δ
  domI : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
    pre.length < (recArgTys d j Tj ls).length →
    Interp Δ (teleCtx (recArgTys d j Tj ls) pre.length)
      (teleEntry (recArgTys d j Tj ls) pre.length) (pathStage pre) (pathVal pre) (dom path)
  domSlot : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
    pre.length < (recArgTys d j Tj ls).length →
    (dom path).HasType Δ .type ∧
    (dom path).Slot Δ ((teleEntry (recArgTys d j Tj ls) pre.length).subst (pathStage pre))
      e.tm e.inp
  wit : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
    RecWitness Δ d j Tj ls (es.map (·.tm)) (es.map (·.inp)) (wq path) (wc path) (wfs path)
  leaf : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
    Interp Δ ((iotaCtx d (wc path)).map (·.instL ls)).reverse
      ((iotaBody d (wq path) (wc path)).instL ls) (iotaStage d (es.map (·.tm)) (wfs path))
      (iotaVal d (wc path).fields.length (fieldSrc d ls (wc path)) (es.map (·.inp))) (leafOut es)
  codI : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
    Interp Δ (recArgTys d j Tj ls).reverse (recCod d j Tj) (pathStage es) (pathVal es)
      (dcod path)
  codSlot : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
    (dcod path).HasType Δ .type ∧
    (dcod path).Slot Δ ((recCod d j Tj).subst (pathStage es))
      (VExpr.appN (.const rn ls) (es.map (·.tm))) (leafOut es)

theorem RecData.interp {Δ Γ : List VExpr} {rn d j Tj} {ls : List VLevel} {σ ρ m}
    {cs : TShape} {dom dcod : List Nat → TShape} {wq wc wfs} (hr : RecSpecG rn d j Tj)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) (hle : m.LE Δ cs) :
    Interp Δ Γ (.const rn ls) σ ρ m :=
  .recConst hr hδ hi hls hlen D.curried D.wf D.domI D.domSlot D.wit D.leaf D.codI D.codSlot hle

theorem RecData.subst {Δ Θ : List VExpr} (hΘ : ⊢ Θ) {τ : Subst} (W : SubstEq Θ τ τ Δ)
    {rn d j Tj} {ls : List VLevel} {cs : TShape} {dom dcod : List Nat → TShape} {wq wc wfs}
    (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) :
    RecData Θ rn d j Tj ls (cs.subst τ) (fun path => (dom path).subst τ)
      (fun path => (dcod path).subst τ) wq wc (fun path => (wfs path).map (·.subst τ)) := by
  have hlen_map {es : List (Entry TShape)} : (es.map (Entry.substT τ)).length = es.length :=
    List.length_map ..
  refine ⟨?_, D.wf.subst hΘ W, fun path pre e hf hl => ?_, fun path pre e hf hl => ?_,
    fun path es hf hl => ?_, fun path es hf hl => ?_, fun path es hf hl => ?_,
    fun path es hf hl => ?_⟩
  · simpa using CurriedI.subst (CurriedIOut.true (Ts := [])) hΘ W D.curried
  · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    rw [List.length_map] at hl
    have := (D.domI path pre₀ e₀ hf₀ hl).subst hΘ W
    rwa [List.length_map, pathStage_map, pathVal_map]
  · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    rw [List.length_map] at hl
    obtain ⟨hty, hsl⟩ := D.domSlot path pre₀ e₀ hf₀ hl
    refine ⟨hty.subst hΘ W, ?_⟩
    have := hsl.subst hΘ W
    rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
  · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [hlen_map] at hl
    have := (D.wit path es₀ hf₀ hl).subst hΘ W
    simpa [List.map_map, Function.comp_def, Entry.substT] using this
  · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [hlen_map] at hl
    have := (D.leaf path es₀ hf₀ hl).subst hΘ W
    rw [← iotaStage_map, ← iotaVal_map, ← leafOut_map] at this
    simpa [List.map_map, Function.comp_def, Entry.substT] using this
  · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [hlen_map] at hl
    have := (D.codI path es₀ hf₀ hl).subst hΘ W
    rwa [pathStage_map, pathVal_map]
  · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [hlen_map] at hl
    obtain ⟨hty, hsl⟩ := D.codSlot path es₀ hf₀ hl
    refine ⟨hty.subst hΘ W, ?_⟩
    have := hsl.subst hΘ W
    rw [subst_subst, subst_appN, ← pathStage_map, ← leafOut_map] at this
    simpa [List.map_map, Function.comp_def, Entry.substT, VExpr.subst] using this

theorem Interp.recConst_data {Δ Γ : List VExpr} {rn d j Tj} {ls : List VLevel} {σ ρ m}
    (hr : RecSpecG rn d j Tj) (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none)
    (H : Interp Δ Γ (.const rn ls) σ ρ m) :
    m.2 = .bot ∨ ∃ cs dom dcod wq wc wfs, RecData Δ rn d j Tj ls cs dom dcod wq wc wfs ∧
      m.LE Δ cs := by
  cases H with
  | bot => exact .inl rfl
  | const hδ' => cases hδ.symm.trans hδ'
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst hc => exact absurd hc.1 hr.notCtor
  | recConst hr' _ _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    obtain ⟨rfl, rfl, rfl⟩ := hr.unique hr'
    exact .inr ⟨_, _, _, _, _, _, ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩, h14⟩
  | quotConst hq => exact (hq.not_recG quot_mem hr).elim
  | mkConst hq => exact (hq.not_recG quotMk_mem hr).elim
  | liftConst hq => exact (hq.not_recG quotLift_mem hr).elim

/-! ### Joins -/

theorem Forall₂.take' {α β : Type _} {R : α → β → Prop} :
    ∀ (n : Nat) {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ R (l.take n) (l'.take n)
  | 0, _, _, _ => by simp
  | _+1, _, _, .nil => .nil
  | n+1, _, _, .cons h t => .cons h (take' n t)

theorem Forall₂.append' {α β : Type _} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {e : List β}, List.Forall₂ R a b →
      List.Forall₂ R c e → List.Forall₂ R (a ++ c) (b ++ e)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h' => .cons h (append' t h')

theorem getLast_getD_mem {α : Type _} {a : α} : ∀ {l : List α}, l ≠ [] → l.getLast?.getD a ∈ l
  | [b], _ => by simp
  | b :: c :: l, _ => by
    rw [List.getLast?_cons_cons]; exact .tail _ (getLast_getD_mem (List.cons_ne_nil _ _))

theorem lift_inputs_le {Δ : List VExpr} (hΔ : ⊢ Δ) : ∀ {es₀ es : List (Entry TShape)},
    List.Forall₂ LiftRel es₀ es → (∀ e ∈ es₀, e.inp.WF Δ) →
    List.Forall₂ (TShape.LE Δ) (es₀.map (·.inp)) (es.map (·.inp))
  | _, _, .nil, _ => .nil
  | _, _, .cons ⟨_, hj, _, rfl⟩ t, hw =>
    .cons (TShape.LE.le_lift hΔ hj (hw _ (.head _))) (lift_inputs_le hΔ t fun e he => hw e (.tail _ he))

theorem LiftRel.getLast : ∀ {es₀ es : List (Entry TShape)}, List.Forall₂ LiftRel es₀ es →
    es₀ ≠ [] → ∃ j, (es₀.getLast?.getD Entry.dflt).inp.1 ≤ j ∧
      (es₀.getLast?.getD Entry.dflt).out.1 ≤ j ∧
      es.getLast?.getD Entry.dflt = ⟨(es₀.getLast?.getD Entry.dflt).tm,
        (es₀.getLast?.getD Entry.dflt).inp.lift j, (es₀.getLast?.getD Entry.dflt).out.lift j⟩
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h .nil, _ => by simpa using h
  | _, _, .cons _ (.cons (a := e₁) (b := e₁') h₁ t), _ => by
    have := LiftRel.getLast (.cons h₁ t) (List.cons_ne_nil _ _)
    simpa only [List.getLast?_cons_cons] using this

theorem getLast_inp {es : List (Entry TShape)} :
    (es.map (·.inp)).getLast?.getD TShape.bot = (es.getLast?.getD Entry.dflt).inp := by
  rw [List.getLast?_map]; cases es.getLast? <;> rfl

theorem RecWitness.lift {Δ : List VExpr} {d j Tj ls ts q c fs} {es₀ es : List (Entry TShape)}
    (hr : List.Forall₂ LiftRel es₀ es)
    (h : RecWitness Δ d j Tj ls ts (es₀.map (·.inp)) q c fs) :
    RecWitness Δ d j Tj ls ts (es.map (·.inp)) q c fs := by
  obtain ⟨hq, ⟨hrel, hne', k, lsc, psc, fl, fv, hx, hl⟩ | hP⟩ := h
  · have hne : es₀ ≠ [] := by rintro rfl; cases hx
    obtain ⟨j', hj, -, he⟩ := LiftRel.getLast hr hne
    rw [getLast_inp] at hx
    obtain ⟨j', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by rw [hx] at hj; simp at hj; omega⟩
    refine ⟨hq, .inl ⟨hrel, hne', j', lsc, psc, fl, fv.map (Shape.lift j'), ?_, hl⟩⟩
    rw [getLast_inp, he, hx]; rfl
  · exact ⟨hq, .inr hP⟩

/-- Above a constructor shape is a constructor shape at equal labels whose fields are above. -/
theorem TShape.ctor_le {Δ : List VExpr} (hΔ : ⊢ Δ) {y : TShape} {k} {cn : Name}
    {ls : List VLevel} {ps fl : List VExpr} {fv : List (Shape k)}
    (h : (Shape.T (n := k+1) (.ctor cn ls ps fl fv)).LE Δ y) :
    ∃ j ls' ps' fl' fv', y = Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv') ∧
      CtorLabelEq Δ cn ls ps fl cn ls' ps' fl' ∧
      List.Forall₂ (fun a b => TShape.LE Δ a.T b.T) fv fv' := by
  obtain ⟨n, t⟩ := y
  obtain ⟨M, hkM, hnM, h2⟩ := TShape.LE.src_succ (t := t) h
  cases n with
  | zero => cases t <;> cases h2
  | succ n =>
    cases t with
    | ctor cn' ls' ps' fl' fv' =>
      have hl : CtorLabelEq Δ cn ls ps fl cn' ls' ps' fl' := h2.1
      cases hl.1
      refine ⟨n, ls', ps', fl', fv', rfl, hl, Forall₂.imp (Forall₂.map_iff.1 h2.2.1)
        fun a _ b _ hab => ?_⟩
      exact (TShape.LE.def hΔ hkM (Nat.le_of_succ_le_succ hnM)).2 hab
    | _ => cases h2

theorem forall₂_getElem?_left {α β : Type _} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {k : Nat} {a : α}, l₁[k]? = some a →
      ∃ b, l₂[k]? = some b ∧ R a b
  | _, _, .nil, _, _, e => by simp at e
  | _, _, .cons hab _, 0, _, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ h, k+1, _, e => by
    simpa using forall₂_getElem?_left h (by simpa using e)

/-- A constructor shape's field below another's is below the other's field there. -/
theorem TShape.LE.field {Δ : List VExpr} (hΔ : ⊢ Δ) {x z y : TShape} {k : Nat}
    (h : x.LE Δ z) (hy : x.fields[k]? = some y) : ∃ w, z.fields[k]? = some w ∧ y.LE Δ w := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> simp [TShape.fields] at hy | succ n
  cases s with
  | ctor cn ls ps fl fv =>
    obtain ⟨j, ls', ps', fl', fv', rfl, -, hf⟩ := TShape.ctor_le hΔ h
    simp only [TShape.fields, List.getElem?_map, Option.map_eq_some_iff] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, hab⟩ := forall₂_getElem?_left hf ha
    exact ⟨b.T, ⟨b, hb, rfl⟩, hab⟩
  | _ => simp [TShape.fields] at hy

/-- The projection clause's condition on its subject moves up the order. -/
theorem TShape.projOK_le {Δ : List VExpr} (hΔ : ⊢ Δ) {x z y : TShape} {k : Nat}
    (hy : x.fields[k]? = some y) (hle : x.LE Δ z)
    (hc : ∀ cn ls ps d t T c, x.ctorHead = some (cn, ls, ps) → CtorSpec cn d t T c →
      ∀ j ≤ k, d.ProjAllowed c ls j) :
    ∀ cn ls ps d t T c, z.ctorHead = some (cn, ls, ps) → CtorSpec cn d t T c →
      ∀ j ≤ k, d.ProjAllowed c ls j := by
  intro cn ls ps d t T c he hcs
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> simp [TShape.fields] at hy | succ n
  cases s with
  | ctor cn₁ ls₁ ps₁ fl₁ fv₁ =>
    obtain ⟨j, lz, pz, flz, fvz, rfl, hl, -⟩ := TShape.ctor_le hΔ hle
    simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hnz := hc _ _ _ d t T c rfl hcs
    exact fun j hj => (hnz j hj).congr hl.2.1
  | _ => simp [TShape.fields] at hy

theorem padSlots_length (m : Nat) (L : List TShape) : (padSlots m L).length = m := by
  simp only [padSlots, List.length_take, List.length_append, List.length_replicate]; omega

theorem padSlots_of_length {m : Nat} {L : List TShape} (h : L.length = m) : padSlots m L = L := by
  simp only [padSlots, List.take_append_of_le_length (Nat.le_of_eq h.symm),
    List.take_of_length_le (Nat.le_of_eq h)]

theorem forall₂_replicate_left {α β : Type _} {R : α → β → Prop} {a : α} (h : ∀ b, R a b) :
    ∀ (L : List β), List.Forall₂ R (List.replicate L.length a) L
  | [] => .nil
  | _ :: L => .cons (h _) (forall₂_replicate_left h L)

theorem padSlots_forall₂ {R : TShape → TShape → Prop} (hb : R TShape.bot TShape.bot) {m : Nat}
    {L L' : List TShape} (h : List.Forall₂ R L L') :
    List.Forall₂ R (padSlots m L) (padSlots m L') := by
  refine Forall₂.take' m (Forall₂.append' h ?_)
  have := forall₂_replicate_left (R := fun _ _ => True) (a := TShape.bot) (fun _ => trivial)
    (List.replicate m TShape.bot)
  rw [List.length_replicate] at this
  exact Forall₂.imp this fun a ha b hb' _ => by
    rw [(List.eq_of_mem_replicate ha), (List.eq_of_mem_replicate hb')]; exact hb

theorem padSlots_nil_left {R : TShape → TShape → Prop} (hb : ∀ z, R TShape.bot z) (m : Nat)
    (L : List TShape) : List.Forall₂ R (padSlots m []) (padSlots m L) := by
  have h := forall₂_replicate_left hb (padSlots m L)
  rw [padSlots_length] at h
  have e : padSlots m [] = List.replicate m TShape.bot := by
    simp only [padSlots, List.nil_append, List.take_replicate, Nat.min_self]
  rw [e]; exact h

/-- The padded field slots grow with the shape. -/
theorem padSlots_fieldSlots_le {Δ : List VExpr} (hΔ : ⊢ Δ) (m : Nat) {x y : TShape}
    (h : x.LE Δ y) :
    List.Forall₂ (TShape.LE Δ) (padSlots m (fieldSlots x)) (padSlots m (fieldSlots y)) := by
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => exact padSlots_nil_left (fun _ => TShape.bot_le' rfl) m _
  | succ n =>
    cases s with
    | ctor cn ls ps fl fv =>
      obtain ⟨j, ls', ps', fl', fv', rfl, -, hfv⟩ := TShape.ctor_le hΔ h
      exact padSlots_forall₂ (TShape.bot_le' rfl) (Forall₂.map_iff.2 hfv)
    | _ => exact padSlots_nil_left (fun _ => TShape.bot_le' rfl) m _

theorem Forall₂.getD' {α : Type _} {R : α → α → Prop} {a : α} (ha : R a a) :
    ∀ {l l' : List α}, List.Forall₂ R l l' → ∀ k, R (l.getD k a) (l'.getD k a)
  | _, _, .nil, _ => ha
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ t, k + 1 => Forall₂.getD' ha t k

/-- Index-read field inputs are related where the inputs are. -/
theorem fieldVals_some_forall₂ {R : TShape → TShape → Prop} (hb : R TShape.bot TShape.bot)
    {d : VInductDecl} {m : Nat} {xs xs' : List TShape} (h : List.Forall₂ R xs xs') :
    ∀ (ixs : List (Option Nat)),
      List.Forall₂ R (fieldVals d m (some ixs) xs) (fieldVals d m (some ixs) xs')
  | [] => .nil
  | o :: ixs => by
    refine .cons ?_ (fieldVals_some_forall₂ hb (d := d) (m := m) h ixs)
    cases o with
    | none => exact hb
    | some i => exact Forall₂.getD' hb h _

theorem iotaList_le {Δ : List VExpr} (hΔ : ⊢ Δ) {d : VInductDecl} {m : Nat} {src}
    {xs xs' : List TShape} (hle : List.Forall₂ (TShape.LE Δ) xs xs') :
    List.Forall₂ (TShape.LE Δ) (iotaList d m src xs) (iotaList d m src xs') := by
  refine Forall₂.append' (Forall₂.take' _ hle) ?_
  cases src with
  | none =>
    exact padSlots_fieldSlots_le hΔ m
      (Forall₂.getLast_getD (a := TShape.bot) (b := TShape.bot) (TShape.bot_le' rfl) hle)
  | some ixs => exact fieldVals_some_forall₂ (TShape.bot_le' rfl) hle ixs

theorem iotaVal_lift_le {Δ : List VExpr} (hΔ : ⊢ Δ) {d : VInductDecl} {m : Nat} {src}
    {es₀ es : List (Entry TShape)} (hr : List.Forall₂ LiftRel es₀ es)
    (hw : ∀ e ∈ es₀, e.inp.WF Δ)
    {Γ : List VExpr} :
    (iotaVal d m src (es₀.map (·.inp))).LE Δ Γ (iotaVal d m src (es.map (·.inp))) :=
  fun {i _} _ => Valuation.ofList_le (iotaList_le hΔ (lift_inputs_le hΔ hr hw)) i

/-- A witness indexed by the paths of a join: the left side's below the left graph's length,
the right side's past it. -/
def mergeW {α : Type} (L : Nat) (f₁ f₂ : List Nat → α) : List Nat → α
  | [] => f₁ []
  | i :: is => if i < L then f₁ (i :: is) else f₂ ((i - L) :: is)

section
variable {Δ : List VExpr} (hΔ : ⊢ Δ) {rn d j Tj} {ls : List VLevel} {cs : TShape}
  {dom dcod : List Nat → TShape} {wq wc wfs}
  (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) {K : Nat} (hK : cs.1 ≤ K)
include hΔ D hK

theorem RecData.lift_dom {path pre e} (hf : (cs.lift K).follow path = some (pre ++ [e]))
    (hl : pre.length < (recArgTys d j Tj ls).length) :
    Interp Δ (teleCtx (recArgTys d j Tj ls) pre.length)
      (teleEntry (recArgTys d j Tj ls) pre.length) (pathStage pre) (pathVal pre) (dom path) ∧
    (dom path).HasType Δ .type ∧
    (dom path).Slot Δ ((teleEntry (recArgTys d j Tj ls) pre.length).subst (pathStage pre))
      e.tm e.inp := by
  obtain ⟨es, hes, hrel⟩ := TShape.follow_lift hK hf
  obtain ⟨pre₀, e₀, rfl, hpre, ⟨j, hj, -, rfl⟩⟩ := Forall₂.append_single_inv hrel
  have hwes := TShape.follow_wf D.wf hes
  have hlen' : pre₀.length = pre.length := Lean4Lean.List.Forall₂.length_eq hpre
  have hstage : pathStage pre = pathStage pre₀ := by simp only [pathStage, map_tm_of_lift hpre]
  have hinp := lift_inputs_le hΔ hpre fun e he => (hwes e (List.mem_append_left _ he)).1
  have hI := D.domI path pre₀ e₀ hes (hlen' ▸ hl)
  obtain ⟨hty, hsl⟩ := D.domSlot path pre₀ e₀ hes (hlen' ▸ hl)
  rw [hlen'] at hI hsl
  refine ⟨?_, hty, hsl.1.lift_subject hΔ hj, ?_⟩
  · rw [hstage]
    exact hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hinp i
  · rw [hstage]; exact hsl.2

theorem RecData.lift_full {path es} (hf : (cs.lift K).follow path = some es)
    (hl : es.length = (recArgTys d j Tj ls).length) :
    RecWitness Δ d j Tj ls (es.map (·.tm)) (es.map (·.inp)) (wq path) (wc path) (wfs path) ∧
    Interp Δ ((iotaCtx d (wc path)).map (·.instL ls)).reverse
      ((iotaBody d (wq path) (wc path)).instL ls) (iotaStage d (es.map (·.tm)) (wfs path))
      (iotaVal d (wc path).fields.length (fieldSrc d ls (wc path)) (es.map (·.inp))) (leafOut es) ∧
    Interp Δ (recArgTys d j Tj ls).reverse (recCod d j Tj) (pathStage es) (pathVal es)
      (dcod path) ∧
    (dcod path).HasType Δ .type ∧
    (dcod path).Slot Δ ((recCod d j Tj).subst (pathStage es))
      (VExpr.appN (.const rn ls) (es.map (·.tm))) (leafOut es) := by
  obtain ⟨es₀, hes, hrel⟩ := TShape.follow_lift hK hf
  have hwes := TShape.follow_wf D.wf hes
  have hl₀ : es₀.length = (recArgTys d j Tj ls).length :=
    (Lean4Lean.List.Forall₂.length_eq hrel).trans hl
  have htm := map_tm_of_lift hrel
  have hne : es₀ ≠ [] := by
    rintro rfl; simp at hl₀; have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls); omega
  obtain ⟨jj, -, hjo, hlast⟩ := LiftRel.getLast hrel hne
  have hleaf : leafOut es = (leafOut es₀).lift jj := by simp only [leafOut, hlast]
  have hW := D.wit path es₀ hes hl₀
  have hinp := lift_inputs_le hΔ hrel fun e he => (hwes e he).1
  have hpv : (pathVal es₀).LE Δ (recArgTys d j Tj ls).reverse (pathVal es) :=
    fun {i _} _ => Valuation.ofList_le hinp i
  have hps : pathStage es = pathStage es₀ := by simp only [pathStage, htm]
  obtain ⟨hty, hsl⟩ := D.codSlot path es₀ hes hl₀
  refine ⟨htm ▸ hW.lift hrel, ?_, ?_, hty, ?_⟩
  · rw [htm, hleaf]
    exact Interp.lift hΔ hjo ((D.leaf path es₀ hes hl₀).mono_val hΔ
      (iotaVal_lift_le hΔ hrel (fun e he => (hwes e he).1)))
  · rw [hps]; exact (D.codI path es₀ hes hl₀).mono_val hΔ hpv
  · rw [hps, htm, hleaf]; exact ⟨hsl.1.lift_subject hΔ hjo, hsl.2⟩

end

theorem RecData.join {Δ : List VExpr} (hΔ : ⊢ Δ) {rn d j Tj} {ls : List VLevel}
    {cs₁ cs₂ : TShape} {dom₁ dcod₁ dom₂ dcod₂ : List Nat → TShape} {wq₁ wc₁ wfs₁ wq₂ wc₂ wfs₂}
    (D₁ : RecData Δ rn d j Tj ls cs₁ dom₁ dcod₁ wq₁ wc₁ wfs₁)
    (D₂ : RecData Δ rn d j Tj ls cs₂ dom₂ dcod₂ wq₂ wc₂ wfs₂) (hcc : cs₁.Compat Δ cs₂) :
    RecData Δ rn d j Tj ls (cs₁.join cs₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length dom₁ dom₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length dcod₁ dcod₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length wq₁ wq₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length wc₁ wc₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length wfs₁ wfs₂) := by
  have hne : (recArgTys d j Tj ls).length ≠ 0 := by
    have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls); omega
  refine ⟨CurriedI.join (CurriedIOut.true (Ts := recArgTys d j Tj ls)) hΔ (by simp) hcc D₁.wf D₂.wf D₁.curried D₂.curried,
    D₁.wf.join hΔ hcc D₂.wf, fun path pre e hf hl => ?_, fun path pre e hf hl => ?_,
    fun path es hf hl => ?_, fun path es hf hl => ?_, fun path es hf hl => ?_,
    fun path es hf hl => ?_⟩
  all_goals
    cases path with
    | nil =>
      simp only [TShape.follow, Option.some.injEq] at hf
      first
      | (subst hf; exact absurd hl.symm hne)
      | simp at hf
    | cons i is =>
      rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
      · simp only [mergeW, hi', ite_true]
        first
        | exact (D₁.lift_dom hΔ (Nat.le_max_left ..) hf' hl).1
        | exact (D₁.lift_dom hΔ (Nat.le_max_left ..) hf' hl).2
        | exact (D₁.lift_full hΔ (Nat.le_max_left ..) hf' hl).1
        | exact (D₁.lift_full hΔ (Nat.le_max_left ..) hf' hl).2.1
        | exact (D₁.lift_full hΔ (Nat.le_max_left ..) hf' hl).2.2.1
        | exact (D₁.lift_full hΔ (Nat.le_max_left ..) hf' hl).2.2.2
      · simp only [mergeW, Nat.not_lt.2 hi', ite_false]
        first
        | exact (D₂.lift_dom hΔ (Nat.le_max_right ..) hf' hl).1
        | exact (D₂.lift_dom hΔ (Nat.le_max_right ..) hf' hl).2
        | exact (D₂.lift_full hΔ (Nat.le_max_right ..) hf' hl).1
        | exact (D₂.lift_full hΔ (Nat.le_max_right ..) hf' hl).2.1
        | exact (D₂.lift_full hΔ (Nat.le_max_right ..) hf' hl).2.2.1
        | exact (D₂.lift_full hΔ (Nat.le_max_right ..) hf' hl).2.2.2


/-! ## The type former clause's premises -/

theorem TShape.indAtomF_le {Δ : List VExpr} (hΔ : ⊢ Δ) {s s' : Name} {ls ls' : List VLevel}
    {as as' : List VExpr} {fc fc' : TShape} (h : IndLabelEq Δ s ls as s' ls' as')
    (hfc : fc.LE Δ fc') :
    (TShape.indAtomF s ls as fc).LE Δ (TShape.indAtomF s' ls' as' fc') := by
  have k₁ : fc.1 ≤ max fc.1 fc'.1 := Nat.le_max_left ..
  have k₂ : fc'.1 ≤ max fc.1 fc'.1 := Nat.le_max_right ..
  exact (TShape.LE.def hΔ (k := max fc.1 fc'.1 + 1) (Nat.succ_le_succ k₁)
    (Nat.succ_le_succ k₂)).2 ⟨h, TShape.LE.def_mp k₁ k₂ hfc⟩

theorem TShape.indAtomF_compat {Δ : List VExpr} {s s' : Name} {ls ls' : List VLevel}
    {as as' : List VExpr} {fc fc' : TShape} (h : IndLabelEq Δ s ls as s' ls' as')
    (hfc : fc.Compat Δ fc') :
    (TShape.indAtomF s ls as fc).Compat Δ (TShape.indAtomF s' ls' as' fc') := by
  have k₁ : fc.1 ≤ max fc.1 fc'.1 := Nat.le_max_left ..
  have k₂ : fc'.1 ≤ max fc.1 fc'.1 := Nat.le_max_right ..
  exact (TShape.Compat.def (k := max fc.1 fc'.1 + 1) (Nat.succ_le_succ k₁)
    (Nat.succ_le_succ k₂)).2 ⟨h, (TShape.Compat.def k₁ k₂).1 hfc⟩

theorem TShape.indAtomF_wf {Δ : List VExpr} {s : Name} {ls : List VLevel} {as : List VExpr}
    {fc : TShape} (h : IndLabelEq Δ s ls as s ls as) (hfc : fc.WF Δ) :
    (TShape.indAtomF s ls as fc).WF Δ := ⟨h, trivial, hfc⟩

/-- Below an inductive shape is `⊥`, or an inductive shape at an equal label whose field code is
below. -/
theorem TShape.le_indAtomF {Δ : List VExpr} (hΔ : ⊢ Δ) {m : TShape} {s : Name}
    {ls : List VLevel} {as : List VExpr} {fc : TShape}
    (h : m.LE Δ (TShape.indAtomF s ls as fc)) :
    m.2 = .bot ∨ ∃ k ls' as' fc', m = Shape.T (n := k+1) (.ind s ls' as' fc') ∧
      IndLabelEq Δ s ls' as' s ls as ∧ fc'.T.LE Δ fc := by
  obtain ⟨n, x⟩ := m
  obtain ⟨M, hfM, hnM, h2⟩ := TShape.LE.at_succ (s := x) (t := Shape.ind s ls as fc.2) h
  cases n with
  | zero => cases x with | bot => exact .inl rfl | sort => cases h2
  | succ n =>
    cases x with
    | bot => exact .inl rfl
    | ind s' ls' as' fc' =>
      have hl : IndLabelEq Δ s' ls' as' s ls as := h2.1
      cases hl.1
      exact .inr ⟨n, ls', as', fc', rfl, hl,
        (TShape.LE.def hΔ (Nat.le_of_succ_le_succ hnM) hfM).2 h2.2⟩
    | _ => cases h2

theorem TShape.leafOf_wf {Δ : List VExpr} {m : TShape} {path : List Nat}
    {es : List (Entry TShape)} (hw : m.WF Δ) (hf : m.follow path = some es) :
    (m.leafOf es).WF Δ := by
  unfold TShape.leafOf
  cases h : es.getLast? with
  | none => exact hw
  | some e => exact (TShape.follow_wf hw hf e (List.mem_of_getLast? h)).2

/-- The premises of `Interp.indConst` about the curried shape `cs` and its witnesses. -/
structure IndData (Δ : List VExpr) (s : Name) (d : VInductDecl) (T : VInductiveType)
    (ls : List VLevel) (cs : TShape) (dom fcs : List Nat → TShape) : Prop where
  curried : CurriedI (fun _ _ _ _ => True) Δ [] [] (indArgTys d T ls) cs
  wf : cs.WF Δ
  domI : ∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (indArgTys d T ls).length →
    Interp Δ (teleCtx (indArgTys d T ls) pre.length) (teleEntry (indArgTys d T ls) pre.length)
      (pathStage pre) (pathVal pre) (dom path)
  domSlot : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
    pre.length < (indArgTys d T ls).length → (dom path).HasType Δ .type ∧
    (dom path).Slot Δ ((teleEntry (indArgTys d T ls) pre.length).subst (pathStage pre))
      e.tm e.inp
  fcI : ∀ path es, cs.follow path = some es → es.length = (indArgTys d T ls).length →
    Interp Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage es) (pathVal es)
      (fcs path)
  leaf : ∀ path es, cs.follow path = some es → es.length = (indArgTys d T ls).length →
    (fcs path).HasType Δ .type ∧
    (cs.leafOf es).LE Δ (TShape.indAtomF s ls (es.map (·.tm)) (fcs path))

theorem IndData.interp {Δ Γ : List VExpr} {s d t T} {ls : List VLevel} {σ ρ m}
    {cs : TShape} {dom fcs : List Nat → TShape} (hT : IndSpec s d t T)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (D : IndData Δ s d T ls cs dom fcs) (hle : m.LE Δ cs) :
    Interp Δ Γ (.const s ls) σ ρ m :=
  .indConst hT hls hlen D.curried D.wf D.domI D.domSlot D.fcI D.leaf hle

theorem Interp.indConst_data {Δ Γ : List VExpr} {s d t T} {ls : List VLevel} {σ ρ m}
    (hT : IndSpec s d t T) (H : Interp Δ Γ (.const s ls) σ ρ m) :
    m.2 = .bot ∨ (∀ l ∈ ls, l.WF LModel.U) ∧ ls.length = d.uvars ∧
      ∃ cs dom fcs, IndData Δ s d T ls cs dom fcs ∧ m.LE Δ cs := by
  cases H with
  | bot => exact .inl rfl
  | const _ hi => cases hi.symm.trans hT.inducts
  | indConst hT' hls hlen h4 h5 h6 h7 h8 h9 h10 =>
    obtain ⟨rfl, rfl, rfl⟩ := hT.unique hT'
    exact .inr ⟨hls, hlen, _, _, _, ⟨h4, h5, h6, h7, h8, h9⟩, h10⟩
  | ctorConst _ _ hi => cases hi.symm.trans hT.inducts
  | recConst _ _ hi => cases hi.symm.trans hT.inducts
  | quotConst hq => exact (hq.not_ind quot_mem hT).elim
  | mkConst hq => exact (hq.not_ind quotMk_mem hT).elim
  | liftConst hq => exact (hq.not_ind quotLift_mem hT).elim

theorem IndData.subst {Δ Θ : List VExpr} (hΘ : ⊢ Θ) {τ : Subst} (W : SubstEq Θ τ τ Δ)
    {s d T} {ls : List VLevel} {cs : TShape} {dom fcs : List Nat → TShape}
    (D : IndData Δ s d T ls cs dom fcs) :
    IndData Θ s d T ls (cs.subst τ) (fun path => (dom path).subst τ)
      (fun path => (fcs path).subst τ) := by
  have hlen_map {es : List (Entry TShape)} : (es.map (Entry.substT τ)).length = es.length :=
    List.length_map ..
  refine ⟨?_, D.wf.subst hΘ W, fun path pre e hf hl => ?_, fun path pre e hf hl => ?_,
    fun path es hf hl => ?_, fun path es hf hl => ?_⟩
  · simpa using CurriedI.subst (CurriedIOut.true (Ts := [])) hΘ W D.curried
  · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    rw [hlen_map] at hl
    have := (D.domI path pre₀ e₀ hf₀ hl).subst hΘ W
    rwa [List.length_map, pathStage_map, pathVal_map]
  · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    rw [hlen_map] at hl
    obtain ⟨hty, hsl⟩ := D.domSlot path pre₀ e₀ hf₀ hl
    refine ⟨hty.subst hΘ W, ?_⟩
    have := hsl.subst hΘ W
    rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
  · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [hlen_map] at hl
    have := (D.fcI path es₀ hf₀ hl).subst hΘ W
    rwa [pathStage_map, pathVal_map]
  · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [hlen_map] at hl
    obtain ⟨hty, hle⟩ := D.leaf path es₀ hf₀ hl
    refine ⟨hty.subst hΘ W, ?_⟩
    have := hle.subst hΘ W
    rw [← TShape.leafOf_subst] at this
    simpa [List.map_map, Function.comp_def, Entry.substT, TShape.subst, Shape.subst] using this

section
variable {Δ : List VExpr} (hΔ : ⊢ Δ) {s d T} {ls : List VLevel} {cs : TShape}
  {dom fcs : List Nat → TShape} (D : IndData Δ s d T ls cs dom fcs) {K : Nat} (hK : cs.1 ≤ K)
include hΔ D hK

theorem IndData.lift_dom {path pre e} (hf : (cs.lift K).follow path = some (pre ++ [e]))
    (hl : pre.length < (indArgTys d T ls).length) :
    Interp Δ (teleCtx (indArgTys d T ls) pre.length) (teleEntry (indArgTys d T ls) pre.length)
      (pathStage pre) (pathVal pre) (dom path) ∧
    (dom path).HasType Δ .type ∧
    (dom path).Slot Δ ((teleEntry (indArgTys d T ls) pre.length).subst (pathStage pre))
      e.tm e.inp := by
  obtain ⟨es, hes, hrel⟩ := TShape.follow_lift hK hf
  obtain ⟨pre₀, e₀, rfl, hpre, ⟨j, hj, -, rfl⟩⟩ := Forall₂.append_single_inv hrel
  have hwes := TShape.follow_wf D.wf hes
  have hlen' : pre₀.length = pre.length := Lean4Lean.List.Forall₂.length_eq hpre
  have hstage : pathStage pre = pathStage pre₀ := by simp only [pathStage, map_tm_of_lift hpre]
  have hinp := lift_inputs_le hΔ hpre fun e he => (hwes e (List.mem_append_left _ he)).1
  have hI := D.domI path pre₀ e₀ hes (hlen' ▸ hl)
  obtain ⟨hty, hsl⟩ := D.domSlot path pre₀ e₀ hes (hlen' ▸ hl)
  rw [hlen'] at hI hsl
  refine ⟨?_, hty, hsl.1.lift_subject hΔ hj, ?_⟩
  · rw [hstage]
    exact hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hinp i
  · rw [hstage]; exact hsl.2

theorem IndData.lift_full {path es} (hf : (cs.lift K).follow path = some es)
    (hl : es.length = (indArgTys d T ls).length) :
    Interp Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage es) (pathVal es)
      (fcs path) ∧
    (fcs path).HasType Δ .type ∧
    ((cs.lift K).leafOf es).LE Δ (TShape.indAtomF s ls (es.map (·.tm)) (fcs path)) := by
  obtain ⟨es₀, hes, hrel⟩ := TShape.follow_lift hK hf
  have hwes := TShape.follow_wf D.wf hes
  have hl₀ : es₀.length = (indArgTys d T ls).length :=
    (Lean4Lean.List.Forall₂.length_eq hrel).trans hl
  have htm := map_tm_of_lift hrel
  have hinp := lift_inputs_le hΔ hrel fun e he => (hwes e he).1
  have hpv : (pathVal es₀).LE Δ (indArgTys d T ls).reverse (pathVal es) :=
    fun {i _} _ => Valuation.ofList_le hinp i
  have hps : pathStage es = pathStage es₀ := by simp only [pathStage, htm]
  obtain ⟨hty, hle⟩ := D.leaf path es₀ hes hl₀
  obtain ⟨j, hj, hlf⟩ := leafOf_lift hrel hK
  refine ⟨?_, hty, ?_⟩
  · rw [hps]; exact (D.fcI path es₀ hes hl₀).mono_val hΔ hpv
  · rw [hlf, htm]
    exact (TShape.LE.lift_le hΔ hj (TShape.leafOf_wf D.wf hes)).trans hΔ hle

end


end Lean4Lean.Labelled
