import Lean4Lean.Theory.Typing.Labelled.RecConst

/-! # The quotient's constants, at their types

A curried `Quot` shape is hereditarily typed at a Π-code read along `α r` with `⊥` domains
(`sortCode`, `quotCode_named`); a curried `Quot.mk` shape at one whose end is the quotient type's label-only shape
(`mkCode`), as a constructor is; a curried `Quot.lift` shape at one whose end is each leaf's own
code (`liftCode`), as a recursor is. The declared types are literally these telescopes, so these
are the semantic typings the `constDF` rule asks of them. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

theorem foralls_tail_typed {l : VLevel} (hl : l.WF LModel.U) {Q Rs : List VExpr} {R : VExpr}
    (h : ⊢ (Q ++ R :: Rs).reverse) : ∃ v, R :: Q.reverse ⊢ .foralls Rs (.sort l) : .sort v :=
  foralls_sort_typed hl Rs (by simpa using h)

theorem subst_lift_consList_map {B : VExpr} {p : List VExpr} {τ : VExpr.Subst} :
    (B.subst (Subst.dflt.consList p).lift).subst τ.lift =
      B.subst (Subst.dflt.consList (p.map (·.subst τ))).lift := by
  rw [subst_subst, ← Subst.comp_lift, VExpr.Subst.consList_comp, VExpr.Subst.dflt_comp]

/-- The Π-code a curried shape ending in a sort is typed at: `⊥` domains, one entry per entry of
the shape, the sort `l` at the end. -/
def sortCode (l : VLevel) : List VExpr → List VExpr → ∀ {n}, Shape n → Shape n
  | _, [], _, _ => .sort (Univ.mk l)
  | p, R :: Rs, _+1, .lam _ g =>
    .forallE (R.subst (Subst.dflt.consList p))
      ((VExpr.foralls Rs (.sort l)).subst (Subst.dflt.consList p).lift) .bot
      (g.map fun e => ⟨e.tm, .bot, sortCode l (p ++ [e.tm]) Rs e.out⟩)
  | _, _ :: _, _, _ => .bot

theorem sortCode_nil {l : VLevel} {p : List VExpr} {n} {x : Shape n} :
    sortCode l p [] x = .sort (Univ.mk l) := by
  cases n <;> rfl

theorem sortCode_lam {l : VLevel} {p Rs : List VExpr} {R A : VExpr} {n} {g : ShapeFun n} :
    sortCode l p (R :: Rs) (Shape.lam A g) =
      .forallE (R.subst (Subst.dflt.consList p))
        ((VExpr.foralls Rs (.sort l)).subst (Subst.dflt.consList p).lift) .bot
        (g.map fun e => ⟨e.tm, .bot, sortCode l (p ++ [e.tm]) Rs e.out⟩) := rfl

theorem sortCode_bot {l : VLevel} {p Rs : List VExpr} {R : VExpr} {n} :
    sortCode l p (R :: Rs) (.bot : Shape n) = .bot := by
  cases n <;> rfl

theorem sortCode_subst {l : VLevel} {τ : VExpr.Subst} :
    ∀ {Rs p n} {x : Shape n},
      (sortCode l p Rs x).subst τ = sortCode l (p.map (·.subst τ)) Rs (x.subst τ)
  | [], _, _, _ => by rw [sortCode_nil, sortCode_nil, Shape.subst_sort]
  | R :: Rs, p, n, x => by
    cases n with
    | zero => cases x <;> rfl
    | succ n =>
      cases x with
      | lam A g =>
        show Shape.subst (sortCode l p (R :: Rs) (Shape.lam A g)) τ =
          sortCode l _ (R :: Rs) (Shape.lam (A.subst τ) (ShapeFun.subst (Shape.subst · τ) τ g))
        rw [sortCode_lam, sortCode_lam]
        show ShapeS.forallE _ _ _ _ = ShapeS.forallE _ _ _ _
        rw [subst_consList_map, subst_lift_consList_map, Shape.subst_bot]
        congr 1
        simp only [ShapeFun.subst, List.map_map, Function.comp_def, Shape.subst_bot]
        congr 1; funext e; congr 1
        rw [sortCode_subst (Rs := Rs), List.map_append, List.map_singleton]
      | _ => rfl

section
variable {ls : List VLevel} {ul : VLevel} (hq : QuotSpec) (hls : ls = [ul]) (hu : ul.WF LModel.U)
include hq hls hu

/-- Codes at related arguments are compatible. -/
theorem quotCode_compat :
    ∀ (Rs Q : List VExpr), Q ++ Rs = quotArgTys ls → ∀ {Δ p p' n} {x y : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p' → Curried (quotOut ls) Δ p Rs x.T → Curried (quotOut ls) Δ p' Rs y.T →
      (sortCode ul p Rs x).Compat Δ (sortCode ul p' Rs y)
  | [], _, _, _, _, _, _, x, y, _, _, _, _ => by
    rw [sortCode_nil, sortCode_nil]; cases ‹Nat› <;> rfl
  | R :: Rs, Q, hQ, Δ, p, p', _, x, y, hΔ, hp, hx, hy => by
    have O := hq.curriedOut hls hu
    have hTs := hq.quotArgTele hls hu
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rw [sortCode_bot]; exact .bot_left
    rcases hy with hy | ⟨n', A', g', hye, hA', hg'⟩
    · have hy' : y = .bot := hy; subst hy'; rw [sortCode_bot]; exact .bot_right
    cases hxe; cases hye
    rw [sortCode_lam, sortCode_lam]
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    obtain ⟨v, hB⟩ := foralls_tail_typed (hu) (hQ ▸ hTs)
    have hRR : Δ ⊢ R.subst (Subst.dflt.consList p) ≡ R.subst (Subst.dflt.consList p') : .sort u :=
      hR.Lsubst' hΔ hp.2.2
    have hΔR : ⊢ (R.subst (Subst.dflt.consList p) :: Δ) := ⟨hΔ, _, hRR.hasType.1⟩
    refine ⟨⟨.step hRR, .step (hB.Lsubst' hΔR (hp.2.2.lift hR))⟩, .bot_left,
      fun e he e' he' Θ τ hΘ V hlab hin => ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    obtain ⟨e₀', he₀', rfl⟩ := List.mem_map.1 he'
    have hp' : ArgsEq Θ (Q ++ [R]) ((p ++ [e₀.tm]).map (·.subst τ))
        ((p' ++ [e₀'.tm]).map (·.subst τ)) := by
      simp only [List.map_append, List.map_singleton]
      refine (hp.subst hΘ V).snoc hR ?_
      have := hlab.2; rwa [subst_consList_map] at this
    show (Shape.subst (sortCode _ _ Rs e₀.out) τ).Compat Θ (Shape.subst (sortCode _ _ Rs e₀'.out) τ)
    rw [sortCode_subst, sortCode_subst]
    exact quotCode_compat Rs (Q ++ [R]) (by simp [← hQ]) hΘ hp'
      (Curried.subst O hΘ V (hg e₀ he₀).2) (Curried.subst O hΘ V (hg' e₀' he₀').2)

/-- The code is well formed and names the rest of the telescope. -/
theorem quotCode_wf :
    ∀ (Rs Q : List VExpr), Q ++ Rs = quotArgTys ls → ∀ {Δ p n} {x : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p → x.WF Δ → Curried (quotOut ls) Δ p Rs x.T →
      (sortCode ul p Rs x).WF Δ
        ((VExpr.foralls Rs (.sort ul)).subst (Subst.dflt.consList p))
  | [], _, _, _, _, _, _, _, _, _, _ => by
    rw [sortCode_nil]
    exact (TShape.WF.sort_iff (k := _)).2
      ⟨_, rfl, .refl (VEnv.HasType.sort (hu))⟩
  | R :: Rs, Q, hQ, Δ, p, _, x, hΔ, hp, hw, hx => by
    have hTs := hq.quotArgTele hls hu
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rw [sortCode_bot]; exact Shape.WF.bot_mem
    cases hxe
    rw [sortCode_lam]
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    obtain ⟨v, hB⟩ := foralls_tail_typed (hu) (hQ ▸ hTs)
    have hR' := hR.Lsubst hΔ hp.2.2
    have hΔR : ⊢ (R.subst (Subst.dflt.consList p) :: Δ) := ⟨hΔ, _, hR'⟩
    have hB' := hB.Lsubst hΔR (hp.2.2.lift hR)
    have hcomp := quotCode_compat hq hls hu (R :: Rs) Q hQ hΔ hp (.inr ⟨n, A, g, rfl, hA, hg⟩)
      (.inr ⟨n, A, g, rfl, hA, hg⟩)
    rw [sortCode_lam] at hcomp
    refine ⟨⟨u, hR'⟩, ⟨v, hB'⟩, Shape.WF.bot_mem, ⟨fun e he => ?_, hcomp.2.2⟩,
      .refl (.forallEDF hR' hB')⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e₀ he₀
    have htm' := hA.defeqDF htm
    refine ⟨.refl hR', htm', Shape.WF.bot_mem, ?_⟩
    simp only [Option.map_some]
    rw [inst_lift_consList]
    exact quotCode_wf Rs (Q ++ [R]) (by simp [← hQ]) hΔ (hp.snoc hR htm') hout (hg e₀ he₀).2

/-- The code is a type. -/
theorem quotCode_type :
    ∀ (Rs Q : List VExpr), Q ++ Rs = quotArgTys ls → ∀ {Δ p n} {x : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p → x.WF Δ → Curried (quotOut ls) Δ p Rs x.T →
      (sortCode ul p Rs x).T.HasType Δ .type
  | [], _, _, _, _, _, _, _, _, _, _ => by rw [sortCode_nil]; exact .sort rfl
  | R :: Rs, Q, hQ, Δ, p, _, x, hΔ, hp, hw, hx => by
    have hwc := quotCode_wf hq hls hu (R :: Rs) Q hQ hΔ hp hw hx
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rw [sortCode_bot]; exact .bot (.sort rfl)
    cases hxe
    rw [sortCode_lam] at hwc ⊢
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ (hq.quotArgTele hls hu))
    refine .forallE (.bot (.sort rfl)) (fun e he => ?_) hwc.forget
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e₀ he₀
    exact quotCode_type Rs (Q ++ [R]) (by simp [← hQ]) hΔ (hp.snoc hR (hA.defeqDF htm)) hout
      (hg e₀ he₀).2

/-- The code is an approximant of the rest of the telescope, at the arguments so far. -/
theorem quotCode_interp :
    ∀ (Rs Q : List VExpr), Q ++ Rs = quotArgTys ls → ∀ {Δ p n} {x : Shape n} {ρ}, ⊢ Δ →
      ArgsEq Δ Q p p → x.WF Δ → Curried (quotOut ls) Δ p Rs x.T →
      Interp Δ Q.reverse (.foralls Rs (.sort ul)) (Subst.dflt.consList p) ρ
        (sortCode ul p Rs x).T
  | [], _, _, _, _, _, _, _, _, _, _, _ => by rw [sortCode_nil]; exact .sort TShape.sort_le_sort
  | R :: Rs, Q, hQ, Δ, p, _, x, ρ, hΔ, hp, hw, hx => by
    have hwc := quotCode_wf hq hls hu (R :: Rs) Q hQ hΔ hp hw hx
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rw [sortCode_bot]; exact .bot
    cases hxe
    rw [sortCode_lam] at hwc ⊢
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ (hq.quotArgTele hls hu))
    obtain ⟨v, hB⟩ := foralls_tail_typed (hu) (hQ ▸ (hq.quotArgTele hls hu))
    refine .forallE (d := .bot) .bot (.bot (.sort rfl)) hwc.forget (fun e he => ?_)
      (fun e he => ?_) (.refl hwc.forget) ⟨u, hR⟩ ⟨v, hB⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
      exact TShape.Named.bot (.bot (.bot (.sort rfl)))
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e₀ he₀
    have := quotCode_interp Rs (Q ++ [R]) (by simp [← hQ]) (ρ := ρ.push (Shape.T (n := n) .bot))
      hΔ (hp.snoc hR (hA.defeqDF htm)) hout (hg e₀ he₀).2
    rw [Subst.consList_concat] at this
    simpa using this

/-- The curried shape is hereditarily typed at its code, and names the application. -/
theorem quotCode_named :
    ∀ (Rs Q : List VExpr), Q ++ Rs = quotArgTys ls → ∀ {Δ p n} {x : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p → x.WF Δ → Curried (quotOut ls) Δ p Rs x.T →
      (sortCode ul p Rs x).T.Named Δ x.T (VExpr.appN (.const ``Quot ls) p)
  | [], Q, hQ, Δ, p, n, x, hΔ, hp, hw, hx => by
    rw [sortCode_nil]
    simp only [List.append_nil] at hQ; subst hQ
    have hl := hq.quotArgsEq hls hu hp
    have hty : (TShape.quotAtom ls p).HasType Δ
        (Shape.T (n := n) (.sort (Univ.mk ul))) :=
      .quot (TShape.WF.quotAtom hl) fun u' h => by
        cases hls.symm.trans h; exact Bool.le_refl _
    refine .base (fun h => by cases n <;> exact h) (hty.mono_l hΔ hx) ?_
    rcases TShape.le_quotAtom hx with hb | ⟨k, ls', as', he, hl'⟩
    · show Shape.WF Δ x _; rw [show x = .bot from hb]; exact Shape.WF.bot_mem
    cases he
    exact ⟨hl'.refl_l, ls, p, hl', .inl rfl⟩
  | R :: Rs, Q, hQ, Δ, p, _, x, hΔ, hp, hw, hx => by
    have hwc := quotCode_wf hq hls hu (R :: Rs) Q hQ hΔ hp hw hx
    have hty := quotCode_type hq hls hu (R :: Rs) Q hQ hΔ hp hw hx
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rw [sortCode_bot]
      exact TShape.Named.bot (.bot (.bot (.sort rfl)))
    cases hxe
    rw [sortCode_lam] at hwc hty ⊢
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ (hq.quotArgTele hls hu))
    have hTy (e₀ : Entry (Shape n)) (he₀ : e₀ ∈ g) :=
      have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e₀ he₀
      have hp' := hp.snoc hR (hA.defeqDF htm)
      (quotCode_named Rs (Q ++ [R]) (by simp [← hQ]) hΔ hp' hout (hg e₀ he₀).2)
    obtain ⟨hdty, hfty, -⟩ := hty.forallE_inv rfl
    let cs : List (Entry TShape × TShape) := g.map fun e =>
      (⟨e.tm, e.inp.T, e.out.T⟩, (sortCode ul (p ++ [e.tm]) Rs e.out).T)
    have hlam : (Shape.T (n := n+1) (.lam A g)).HasType Δ
        (Shape.T (n := n+1) (.forallE (R.subst (Subst.dflt.consList p))
          ((VExpr.foralls Rs (.sort ul)).subst (Subst.dflt.consList p).lift) .bot
          (g.map fun e => ⟨e.tm, .bot, sortCode ul (p ++ [e.tm]) Rs e.out⟩))) := by
      refine .lam (g₀ := g.map fun e => (e, (sortCode ul (p ++ [e.tm]) Rs e.out).T))
        hdty hfty hw hwc.forget ?_ ?_ ?_ ?_ hA
      · intro e he
        simp only [List.map_map, Function.comp_def, List.map_id'] at he
        exact ⟨(hw.2.2.1.1 e he).2.2.1, (hw.2.2.1.1 e he).2.2.2⟩
      · intro e he
        simp only [List.map_map, Function.comp_def, List.map_id']
        exact TEvaluates.refl hw.2.2.1 e he
      · intro q hq
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hq
        refine .entry ⟨e₀.tm, .bot, _⟩ (List.mem_map.2 ⟨e₀, he₀, rfl⟩) ?_ (TShape.bot_le' rfl)
        have ⟨_, htm, _, _⟩ := hw.2.2.1.1 e₀ he₀
        exact .refl (hR.Lsubst hΔ hp.2.2) (hA.defeqDF htm)
      · intro q hq
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hq
        exact (hTy e₀ he₀).hasType
    refine .pi (cs := cs) hlam (by simp [cs, TShape.entries, Shape.graph, List.map_map,
      Function.comp_def]) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hq
      show TShape.Named Δ _ (Shape.T e₀.inp) _
      rw [(hg e₀ he₀).1]; exact TShape.Named.bot (.bot (.bot (.sort rfl)))
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hq
      refine .entry ⟨e₀.tm, .bot, _⟩ (List.mem_map.2 ⟨e₀, he₀, rfl⟩) ?_ (TShape.bot_le' rfl)
      have ⟨_, htm, _, _⟩ := hw.2.2.1.1 e₀ he₀
      exact .refl (hR.Lsubst hΔ hp.2.2) (hA.defeqDF htm)
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hq
      have := hTy e₀ he₀
      simpa [VExpr.appN_append] using this

end


/-! ## The probe -/

/-- One entry per argument, each taking any input, ending in the label-only shape. -/
def quotProbe (ls : List VLevel) : List VExpr → List VExpr → List VExpr → TShape
  | R :: Rs, pre, a :: rest =>
    let c := quotProbe ls Rs (pre ++ [a]) rest
    Shape.T (n := c.1 + 1) (.lam (R.subst (Subst.dflt.consList pre)) [⟨a, .bot, c.2⟩])
  | _, pre, _ => TShape.quotAtom ls pre

theorem quotProbe_nil {ls : List VLevel} {pre rest : List VExpr} :
    quotProbe ls [] pre rest = TShape.quotAtom ls pre := by cases rest <;> rfl

theorem quotProbe_not_bot {ls : List VLevel} :
    ∀ (Rs pre rest : List VExpr), ¬ (quotProbe ls Rs pre rest).2.IsBot
  | [], _, _ => id
  | _ :: _, _, [] => id
  | _ :: Rs, pre, a :: rest => fun h =>
    quotProbe_not_bot Rs (pre ++ [a]) rest (h _ (List.mem_singleton_self _))

section
variable {ls : List VLevel} {ul : VLevel} (hq : QuotSpec) (hls : ls = [ul]) (hu : ul.WF LModel.U)
include hq hls hu

theorem quotProbe_spec :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = quotArgTys ls → rest.length = Rs.length →
      pre.length = Q.length → ∀ {Δ}, ⊢ Δ →
      ArgsEq Δ (quotArgTys ls) (pre ++ rest) (pre ++ rest) →
      (quotProbe ls Rs pre rest).WF Δ ∧ Curried (quotOut ls) Δ pre Rs (quotProbe ls Rs pre rest)
  | [], Q, pre, rest, hQ, hr, hp, Δ, hΔ, hargs => by
    simp only [List.append_nil] at hQ; subst hQ
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    simp only [List.append_nil] at hargs
    have hl := hq.quotArgsEq hls hu hargs
    exact ⟨TShape.WF.quotAtom hl, .refl (TShape.WF.quotAtom hl)⟩
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, Δ, hΔ, hargs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hq.quotArgTele hls hu)
    have hQ' : (Q ++ [R]) ++ Rs = quotArgTys ls := by simp [← hQ]
    have hargs' : ArgsEq Δ (quotArgTys ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hargs
    obtain ⟨hw, hc⟩ := quotProbe_spec Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hΔ
      hargs'
    have hpa : ArgsEq Δ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hargs').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have hRp := hR.Lsubst hΔ (hpa.take hp hp).2.2
    refine ⟨⟨by simp, fun e he => ?_, ⟨fun e he => ?_, fun e he e' he' Θ τ hΘ W _ _ => ?_⟩,
      .refl hRp⟩, .inr ⟨_, _, _, rfl, .refl hRp, fun e he => ?_⟩⟩
    · cases List.mem_singleton.1 he; exact quotProbe_not_bot Rs (pre ++ [a]) rest
    · cases List.mem_singleton.1 he; exact ⟨.refl hRp, ha, Shape.WF.bot_mem, hw⟩
    · cases List.mem_singleton.1 he; cases List.mem_singleton.1 he'
      exact (hw.subst hΘ W).coherent
    · cases List.mem_singleton.1 he; exact ⟨rfl, hc⟩
  | _ :: _, _, _, [], _, hr, _, _, _, _ => nomatch hr

/-- The probe approximates the application it was built from, at the identity stage. -/
theorem quotProbe_interp {Γ : List VExpr} (hΓ : ⊢ Γ) {ρ} :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = quotArgTys ls → rest.length = Rs.length →
      pre.length = Q.length → ArgsEq Γ (quotArgTys ls) (pre ++ rest) (pre ++ rest) →
      Interp Γ Γ (.appN (.const ``Quot ls) pre) .id ρ (quotProbe ls Rs pre rest) →
      Interp Γ Γ (.appN (.const ``Quot ls) (pre ++ rest)) .id ρ (TShape.quotAtom ls (pre ++ rest))
  | [], _, pre, rest, _, hr, _, _, h => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    rw [quotProbe_nil] at h; simpa using h
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, hall, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = quotArgTys ls := by simp [← hQ]
    have hall' : ArgsEq Γ (quotArgTys ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    obtain ⟨_, hAty⟩ := ha.LisType hΓ
    have hstep : Interp Γ Γ (.appN (.const ``Quot ls) (pre ++ [a])) .id ρ
        (quotProbe ls Rs (pre ++ [a]) rest) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := quotProbe_spec hq hls hu Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr
          (by simp [hp]) hΓ hall'
      refine .app (x := Shape.T (n := (quotProbe ls Rs (pre ++ [a]) rest).1) .bot) h .bot ?_
        (.refl hw) ?_
      · refine .entry _ (List.mem_singleton_self _) ?_ (.refl TShape.WF.bot)
        rw [subst_id]; exact .refl hAty ha
      · exact .of_typed ha (by rw [subst_id]; exact .refl hAty)
    have := quotProbe_interp hΓ Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hall' hstep
    simpa using this
  | _ :: _, _, _, [], _, hr, _, _, _ => nomatch hr



/-- The probe approximates the application it was built from, at any typed stage. -/
theorem quotProbe_interp_at {Γ Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} (W : SubstEq Δ σ σ Γ) :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = quotArgTys ls → rest.length = Rs.length →
      pre.length = Q.length → ArgsEq Γ (quotArgTys ls) (pre ++ rest) (pre ++ rest) →
      Interp Δ Γ (.appN (.const ``Quot ls) pre) σ ρ
        (quotProbe ls Rs (pre.map (·.subst σ)) (rest.map (·.subst σ))) →
      Interp Δ Γ (.appN (.const ``Quot ls) (pre ++ rest)) σ ρ
        (TShape.quotAtom ls ((pre ++ rest).map (·.subst σ)))
  | [], _, pre, rest, _, hr, _, _, h => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    rw [quotProbe_nil] at h; simpa using h
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, hall, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = quotArgTys ls := by simp [← hQ]
    have hall' : ArgsEq Γ (quotArgTys ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have haσ := ha.Lsubst hΔ W
    rw [subst_consList_map] at haσ
    obtain ⟨_, hAty⟩ := haσ.LisType hΔ
    have hallσ := hall'.subst hΔ W
    have hstep : Interp Δ Γ (.appN (.const ``Quot ls) (pre ++ [a])) σ ρ
        (quotProbe ls Rs (pre.map (·.subst σ) ++ [a.subst σ]) (rest.map (·.subst σ))) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := quotProbe_spec hq hls hu Rs (Q ++ [R]) (pre.map (·.subst σ) ++ [a.subst σ])
          (rest.map (·.subst σ)) hQ' (by simpa using hr) (by simp [hp]) hΔ
          (by simpa using hallσ)
      refine .app (x := Shape.T (n := (quotProbe ls Rs (pre.map (·.subst σ) ++ [a.subst σ])
        (rest.map (·.subst σ))).1) .bot) h .bot ?_ (.refl hw) ?_
      · refine .entry _ (List.mem_singleton_self _) ?_ (.refl TShape.WF.bot)
        exact .refl hAty haσ
      · refine .of_typed ha ?_
        rw [subst_consList_map]; exact .refl hAty
    replace hstep : Interp Δ Γ (.appN (.const ``Quot ls) (pre ++ [a])) σ ρ
        (quotProbe ls Rs ((pre ++ [a]).map (·.subst σ)) (rest.map (·.subst σ))) := by
      rw [List.map_append, List.map_singleton]; exact hstep
    have := quotProbe_interp_at hΔ W Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hall'
      hstep
    simpa using this
  | _ :: _, _, _, [], _, hr, _, _, _ => nomatch hr

/-- A type former's application at arguments typed along its telescope has its label-only shape
among its approximants, at any typed stage. -/
theorem quotAtom_interp_at {Γ Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} (W : SubstEq Δ σ σ Γ)
    {args : List VExpr} (hargs : args.length = (quotArgTys ls).length)
    (hall : ArgsEq Γ (quotArgTys ls) args args) :
    Interp Δ Γ (.appN (.const ``Quot ls) args) σ ρ (TShape.quotAtom ls (args.map (·.subst σ))) := by
  have hall' : ArgsEq Γ (quotArgTys ls) ([] ++ args) ([] ++ args) := by simpa using hall
  have hallσ : ArgsEq Δ (quotArgTys ls) ([] ++ args.map (·.subst σ))
      ([] ++ args.map (·.subst σ)) := by simpa using hall.subst hΔ W
  obtain ⟨hw, hc⟩ := quotProbe_spec hq hls hu _ [] [] (args.map (·.subst σ)) rfl
    (by simpa [quotTy0] using hargs) rfl hΔ hallσ
  have := quotProbe_interp_at hq hls hu hΔ (ρ := ρ) W _ [] [] args rfl hargs rfl hall'
    (by simpa using (Interp.quotConst (Γ := Γ) (σ := σ) (ρ := ρ) hq hls hu hc hw (.refl hw)))
  simpa using this

end


section
variable {ls : List VLevel} {ul : VLevel} (hq : QuotSpec) (hls : ls = [ul]) (hu : ul.WF LModel.U)
include hq hls hu

theorem QuotSpec.mkRes_argsEq :
    ArgsEq (mkArgTys ls).reverse (quotArgTys ls) [.bvar 2, .bvar 1] [.bvar 2, .bvar 1] := by
  subst hls
  obtain ⟨⟨-, _, hS⟩, _, hP⟩ := hq.quotArgTele rfl hu
  have l2 : Lookup (mkArgTys [ul]).reverse 2 (.sort ul) :=
    lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl
  have l1 : Lookup (mkArgTys [ul]).reverse 1
      (.forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero))) :=
    lookup_succ' (lookup_zero' rfl) rfl
  exact ⟨rfl, rfl, .cons (.cons .nil hS (.bvar l2)) hP (.bvar l1)⟩

theorem QuotSpec.quot_typed :
    [] ⊢ .const ``Quot ls : .foralls (quotArgTys ls) (.sort ul) := by
  have h : [] ⊢ .const ``Quot ls : quotConst.type.instL ls :=
    .constDF hq.quotC (hq.lsWF hls hu) (hq.lsWF hls hu) (by simp [hls, quotConst_type])
      (forall₂_equiv_refl ls)
  rw [quotConst_type, instL_foralls'] at h
  subst hls; exact h

theorem QuotSpec.mkResTy :
    ∃ ur, (mkArgTys ls).reverse ⊢ .appN (.const ``Quot ls) [.bvar 2, .bvar 1] : .sort ur := by
  have h0 := hq.quot_typed hls hu
  have h1 : (mkArgTys ls).reverse ⊢ .const ``Quot ls :
      (VExpr.foralls (quotArgTys ls) (.sort ul)).subst Subst.dflt := by
    rw [VExpr.closed_subst henv h0]; exact h0.weak0 henv
  have hall := hq.mkRes_argsEq hls hu
  exact ⟨_, VEnv.HasType.appN_substT (Δ := []) h1 hall.1 (by simpa using hall.2.2)⟩

/-- **The code a curried `Quot.mk` shape is hereditarily typed at**, along the rest of the
telescope after the arguments `p` and inputs `xs`. -/
theorem mkCode {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = mkArgTys ls → ∀ {p : List VExpr} {xs : List TShape}
      {m : TShape} {dom : List Nat → TShape},
      ArgsEq Δ Q p p → (∀ x ∈ xs, x.WF Δ) → m.WF Δ →
      CurriedI (mkOut ls (Univ.mk ul).rel) Δ p xs Rs m →
      (∀ path pre e, m.follow path = some (pre ++ [e]) →
        Interp Δ (teleCtx (mkArgTys ls) (Q.length + pre.length))
          (teleEntry (mkArgTys ls) (Q.length + pre.length))
          (Subst.dflt.consList (p ++ pre.map (·.tm))) (Valuation.ofList (xs ++ pre.map (·.inp)))
          (dom path)) →
      (∀ path pre e, m.follow path = some (pre ++ [e]) →
        (dom path).HasType Δ .type ∧
        (dom path).Slot Δ ((teleEntry (mkArgTys ls) (Q.length + pre.length)).subst
          (Subst.dflt.consList (p ++ pre.map (·.tm)))) e.tm e.inp) →
      ∃ a : TShape, Interp Δ Q.reverse
          (.foralls Rs (.appN (.const ``Quot ls) [.bvar 2, .bvar 1]))
          (Subst.dflt.consList p) (Valuation.ofList xs) a ∧
        a.HasType Δ .type ∧
        a.WF Δ ((VExpr.foralls Rs (.appN (.const ``Quot ls) [.bvar 2, .bvar 1])).subst
          (Subst.dflt.consList p)) ∧
        a.Named Δ m (VExpr.appN (.const ``Quot.mk ls) p)
  | [], Q, hQ, p, xs, m, dom, hp, _, hw, hm, _, _ => by
    simp only [List.append_nil] at hQ; subst hQ
    have hall := hq.mkRes_argsEq hls hu
    have hI := quotAtom_interp_at hq hls hu hΔ (σ := Subst.dflt.consList p)
      (ρ := Valuation.ofList xs) (args := [.bvar 2, .bvar 1]) hp.2.2 rfl hall
    have hl := hq.quotArgsEq hls hu (hall.subst hΔ hp.2.2)
    have hwa := TShape.WF.quotAtom hl
    have hta : (TShape.quotAtom ls ([VExpr.bvar 2, .bvar 1].map (·.subst
        (Subst.dflt.consList p)))).HasType Δ .type := .quot hwa fun _ _ => Bool.le_true _
    refine ⟨_, hI, hta, ⟨hwa.1, ls, _, hl, .inl (by simp [VExpr.subst_appN, VExpr.subst])⟩, ?_⟩
    refine .base (fun h => h) ?_ ?_
    · rcases hm with hb | ⟨hr, k, ls', as, y, rfl, _⟩
      · obtain ⟨k, x⟩ := m; have : x = .bot := hb; subst this; exact .bot hta
      · exact .qmk hw hwa fun u' h => by cases hls.symm.trans h; exact hr
    · rcases hm with hb | ⟨hr, k, ls', as, y, rfl, _⟩
      · obtain ⟨k, x⟩ := m; have : x = .bot := hb; subst this; exact .bot_mem
      · exact hw
  | R :: Rs, Q, hQ, p, xs, m, dom, hp, hxs, hw, hm, hd, hs => by
    have hTs : ⊢ (mkArgTys ls).reverse := hq.mkArgTele hls hu
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hQ' : (Q ++ [R]) ++ Rs = mkArgTys ls := by simp [← hQ]
    have hQctx : ⊢ Q.reverse := by
      have : OnCtx (Rs.reverse ++ R :: Q.reverse) (LModel.env.IsType LModel.U) := by
        simpa [← hQ] using hTs
      exact (onCtx_append_right this).1
    have hQR : ⊢ (R :: Q.reverse) := ⟨hQctx, _, hR⟩
    have hwρ : (Valuation.ofList xs).WF Δ Q.reverse := Valuation.ofList_wf hxs
    have hp2 := hp.2.2
    rcases hm with hb | ⟨n, A, g, rfl, hA, hg⟩
    · obtain ⟨k, x⟩ := m; have : x = .bot := hb; subst this
      exact ⟨.bot, .bot, .bot (.sort rfl), TShape.WF.bot (n := 0),
        TShape.Named.bot (.bot (.bot (.sort rfl)))⟩
    -- the rest of the telescope is a type over `R`
    obtain ⟨ur, hres⟩ := hq.mkResTy hls hu
    obtain ⟨v, hB⟩ := foralls_typed Rs (Γ := R :: Q.reverse)
      (by simpa [← hQ] using hTs) (by simpa [← hQ] using hres)
    have hctx0 : teleCtx (mkArgTys ls) Q.length = Q.reverse := by
      simp [teleCtx, ← hQ]
    have hent0 : teleEntry (mkArgTys ls) Q.length = R := by
      simp [teleEntry, ← hQ]
    -- the node's witnesses, one per entry
    have hnode (i : Nat) (hi : i < g.length) :
        Interp Δ Q.reverse R (Subst.dflt.consList p) (Valuation.ofList xs) (dom [i]) ∧
        (dom [i]).HasType Δ .type ∧
        (dom [i]).Slot Δ (R.subst (Subst.dflt.consList p)) g[i].tm g[i].inp.T := by
      have hf := TShape.follow_lam_head (A := A) hi
      have h1 := hd [i] [] _ (by simpa using hf)
      have h2 := hs [i] [] _ (by simpa using hf)
      simp only [List.length_nil, Nat.add_zero, List.map_nil, List.append_nil, hctx0, hent0]
        at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨D, hDI, hDt, hDw, hDle⟩ := dom_join hΔ hQctx hR hp2 hwρ
      (T' := R.subst (Subst.dflt.consList p)) ((List.range g.length).map fun i => dom [i])
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hI, ht, hsl⟩ := hnode i (List.mem_range.1 hi)
        exact ⟨hI, ht, hsl.2⟩)
    have hNV : ∀ e ∈ g, D.Named Δ e.inp.T e.tm := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (hnode i hi).2.2.1.mono_r hΔ
        (hDle _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) hDt
    have hwf' : Shape.WF (n := n+1) Δ (.lam (R.subst (Subst.dflt.consList p)) g) :=
      ⟨hw.1, hw.2.1, hw.2.2.1.retype hA, hA.refl_r⟩
    -- the entries' codes, by recursion
    have hcodes : ∀ e ∈ g, ∃ c', Interp Δ (R :: Q.reverse)
        (.foralls Rs (.appN (.const ``Quot ls) [.bvar 2, .bvar 1]))
        ((Subst.dflt.consList p).cons e.tm) ((Valuation.ofList xs).push e.inp.T) c' ∧
        e.out.T.HasType Δ c' ∧ c'.HasType Δ .type ∧
        c'.WF Δ ((VExpr.foralls Rs (.appN (.const ``Quot ls) [.bvar 2, .bvar 1])).subst
          ((Subst.dflt.consList p).cons e.tm)) ∧
        c'.Named Δ e.out.T (VExpr.app (VExpr.appN (.const ``Quot.mk ls) p) e.tm) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have ⟨_, htm, hinp, hout⟩ := hw.2.2.1.1 g[i] (List.getElem_mem hi)
      have hxs' : ∀ x ∈ xs ++ [g[i].inp.T], x.WF Δ := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hxs x hx
        · cases List.mem_singleton.1 hx; exact hinp
      have hlen1 (pre : List (Entry TShape)) :
          Q.length + (pre.length + 1) = (Q ++ [R]).length + pre.length := by simp; omega
      obtain ⟨a, haI, hat, haw, han⟩ := mkCode hΔ Rs (Q ++ [R]) hQ'
        (p := p ++ [g[i].tm]) (xs := xs ++ [g[i].inp.T]) (m := g[i].out.T)
        (dom := fun path => dom (i :: path))
        (hp.snoc hR (hA.defeqDF htm)) hxs' hout (hg _ (List.getElem_mem hi))
        (fun path pre e' hf => by
          have hf' : (Shape.T (n := n+1) (.lam A g)).follow (i :: path) =
              some ((⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: pre) ++ [e']) := by
            rw [TShape.follow_lam_cons hi, hf]; rfl
          have := hd (i :: path) _ e' hf'
          simp only [List.length_cons, List.map_cons] at this
          rw [hlen1] at this
          simpa using this)
        (fun path pre e' hf => by
          have hf' : (Shape.T (n := n+1) (.lam A g)).follow (i :: path) =
              some ((⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: pre) ++ [e']) := by
            rw [TShape.follow_lam_cons hi, hf]; rfl
          have := hs (i :: path) _ e' hf'
          simp only [List.length_cons, List.map_cons] at this
          rw [hlen1] at this
          simpa using this)
      refine ⟨a, ?_, han.hasType, hat, ?_, ?_⟩
      · have := haI
        rwa [List.reverse_append, Subst.consList_concat, Valuation.ofList_concat] at this
      · have := haw
        rwa [Subst.consList_concat] at this
      · rwa [appN_append_singleton] at han
    obtain ⟨k, dk, f, hPi, hty, -, hinP, hcodes', hcan⟩ :=
      lam_pi_code' (Q := fun e c' => c'.Named Δ e.out.T
          (VExpr.app (VExpr.appN (.const ``Quot.mk ls) p) e.tm))
        hQctx hR hB hΔ hp2 hwρ hDI hDt hDw hwf' hNV (fun hle hty hq => hq.mono_r hΔ hle hty)
        hcodes
    have hle : (Shape.T (n := n+1) (.lam A g)).LE Δ
        (Shape.T (n := n+1) (.lam (R.subst (Subst.dflt.consList p)) g)) :=
      TShape.LE.T.2 ⟨.refl hw.2.2.1, hw.1, hw.2.1, hA, hw.2.2.2⟩
    have hty' := hty.mono_l hΔ hle
    refine ⟨_, hPi, hty.isType, hcan, ?_⟩
    obtain ⟨cs₀, hcsmap, hcsall⟩ := List.exists_pairs (β := TShape)
      (P := fun (e : Entry (Shape n)) (c' : TShape) =>
        TEvaluates Δ f (R.subst (Subst.dflt.consList p)) e.tm e.inp.T c' ∧
          TShape.Named Δ c' e.out.T (VExpr.app (VExpr.appN (.const ``Quot.mk ls) p) e.tm))
      (fun e he => by obtain ⟨c', hc', _, hdc⟩ := hcodes' e he; exact ⟨c', hc', hdc⟩)
    have hcsg : ∀ q ∈ cs₀, q.1 ∈ g := fun q hq => hcsmap ▸ List.mem_map.2 ⟨q, hq, rfl⟩
    refine .pi (cs := cs₀.map fun q => ((⟨q.1.tm, q.1.inp.T, q.1.out.T⟩ : Entry TShape), q.2))
      hty' ?_ (fun pq hpq => ?_) (fun pq hpq => ?_) (fun pq hpq => ?_)
    · show g.map (fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) = _
      rw [← hcsmap]; simp [List.map_map, Function.comp_def]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact hinP q.1 (hcsg q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).2

theorem mkPi_typed : ∃ w, [] ⊢ .foralls (mkArgTys ls) (.appN (.const ``Quot ls) [.bvar 2, .bvar 1]) : .sort w := by
  obtain ⟨_, hres⟩ := hq.mkResTy hls hu
  exact foralls_typed (mkArgTys ls) (Γ := []) (by simpa using hq.mkArgTele hls hu)
    (by simpa using hres)

/-- **A curried `Quot.mk` shape is hereditarily typed at an approximant of its telescope**, and
names the constant. -/
theorem mkConst_named {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape} {dom : List Nat → TShape}
    (hcs : CurriedI (mkOut ls (Univ.mk ul).rel) Δ [] [] (mkArgTys ls) cs) (hw : cs.WF Δ)
    (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp) {σ₀ ρ₀} :
    ∃ a, Interp Δ [] (.foralls (mkArgTys ls) (.appN (.const ``Quot ls) [.bvar 2, .bvar 1])) σ₀ ρ₀ a ∧
      a.HasType Δ .type ∧
      a.WF Δ (VExpr.foralls (mkArgTys ls) (.appN (.const ``Quot ls) [.bvar 2, .bvar 1])) ∧
      a.Named Δ cs (VExpr.const ``Quot.mk ls) := by
  obtain ⟨a, haI, hat, haw, han⟩ := mkCode hq hls hu hΔ _ [] rfl (p := []) (xs := [])
    (dom := dom) ArgsEq.nil (by simp) hw hcs (fun path pre e hf => by simpa using hd path pre e hf)
    (fun path pre e hf => by simpa using hs path pre e hf)
  obtain ⟨_, hpi⟩ := mkPi_typed hq hls hu
  have hcl := VEnv.IsDefEq.closedN henv hpi trivial
  refine ⟨a, (haI.nil_stage hΔ hpi : Interp Δ [] _ σ₀ ρ₀ a), hat, ?_, han⟩
  have := haw
  change TShape.WF Δ a ((VExpr.foralls (mkArgTys ls) (.appN (.const ``Quot ls)
    [.bvar 2, .bvar 1])).subst Subst.dflt) at this
  rwa [hcl.subst_eq Subst.Fixes.zero] at this

end

section
variable {ls : List VLevel} {ul vl : VLevel} (hq : QuotSpec) (hls : ls = [ul, vl])
  (hl : ∀ l ∈ ls, l.WF LModel.U)
include hq hls hl

/-- **The code a curried `Quot.lift` shape is hereditarily typed at**, along the rest of the
telescope after the arguments `p` and inputs `xs`. -/
theorem liftCode {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = liftArgTys ls → ∀ {p : List VExpr} {xs : List TShape}
      {m : TShape} {dom dcod : List Nat → TShape},
      ArgsEq Δ Q p p → (∀ x ∈ xs, x.WF Δ) → m.WF Δ →
      CurriedI (fun _ _ _ _ => True) Δ p xs Rs m →
      (∀ path pre e, m.follow path = some (pre ++ [e]) →
        Q.length + pre.length < (liftArgTys ls).length →
        Interp Δ (teleCtx (liftArgTys ls) (Q.length + pre.length))
          (teleEntry (liftArgTys ls) (Q.length + pre.length))
          (Subst.dflt.consList (p ++ pre.map (·.tm))) (Valuation.ofList (xs ++ pre.map (·.inp)))
          (dom path)) →
      (∀ path pre e, m.follow path = some (pre ++ [e]) →
        Q.length + pre.length < (liftArgTys ls).length →
        (dom path).HasType Δ .type ∧
        (dom path).Slot Δ ((teleEntry (liftArgTys ls) (Q.length + pre.length)).subst
          (Subst.dflt.consList (p ++ pre.map (·.tm)))) e.tm e.inp) →
      (∀ path es, m.follow path = some es → Q.length + es.length = (liftArgTys ls).length →
        Interp Δ (liftArgTys ls).reverse ((.bvar 3))
          (Subst.dflt.consList (p ++ es.map (·.tm))) (Valuation.ofList (xs ++ es.map (·.inp)))
          (dcod path)) →
      (∀ path es, m.follow path = some es → Q.length + es.length = (liftArgTys ls).length →
        (dcod path).HasType Δ .type ∧
        (dcod path).Slot Δ ((VExpr.bvar 3).subst (Subst.dflt.consList (p ++ es.map (·.tm))))
          (VExpr.appN (.const ``Quot.lift ls) (p ++ es.map (·.tm))) (m.leafOf es)) →
      ∃ a : TShape, Interp Δ Q.reverse (.foralls Rs (.bvar 3))
          (Subst.dflt.consList p) (Valuation.ofList xs) a ∧
        a.HasType Δ .type ∧
        a.WF Δ ((VExpr.foralls Rs (.bvar 3)).subst (Subst.dflt.consList p)) ∧
        a.Named Δ m (VExpr.appN (.const ``Quot.lift ls) p)
  | [], Q, hQ, p, xs, m, dom, dcod, _, _, _, _, _, _, hc, hcs => by
    simp only [List.append_nil] at hQ; subst hQ
    have h1 := hc [] [] rfl (by simp)
    obtain ⟨h2, h3⟩ := hcs [] [] rfl (by simp)
    simp only [List.map_nil, List.append_nil] at h1 h2 h3
    exact ⟨_, h1, h2, h3.2, h3.1⟩
  | R :: Rs, Q, hQ, p, xs, m, dom, dcod, hp, hxs, hw, hm, hd, hs, hc, hcs => by
    have hTs : ⊢ (liftArgTys ls).reverse := hq.liftArgTele hl
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hQ' : (Q ++ [R]) ++ Rs = liftArgTys ls := by simp [← hQ]
    have hQctx : ⊢ Q.reverse := by
      have : OnCtx (Rs.reverse ++ R :: Q.reverse) (LModel.env.IsType LModel.U) := by
        simpa [← hQ] using hTs
      exact (onCtx_append_right this).1
    have hwρ : (Valuation.ofList xs).WF Δ Q.reverse := Valuation.ofList_wf hxs
    have hp2 := hp.2.2
    have hlenQ : Q.length < (liftArgTys ls).length := by rw [← hQ]; simp
    rcases hm with hb | ⟨n, A, g, rfl, hA, hg⟩
    · obtain ⟨k, x⟩ := m; have : x = .bot := hb; subst this
      exact ⟨.bot, .bot, .bot (.sort rfl), TShape.WF.bot (n := 0),
        TShape.Named.bot (.bot (.bot (.sort rfl)))⟩
    -- the rest of the telescope is a type over `R`
    have hcod' : (liftArgTys ls).reverse ⊢ .bvar 3 : .sort vl := .bvar (beta_lookup hls)
    obtain ⟨v, hB⟩ := foralls_typed Rs (Γ := R :: Q.reverse)
      (by simpa [← hQ] using hTs) (by simpa [← hQ] using hcod')
    have hctx0 : teleCtx (liftArgTys ls) Q.length = Q.reverse := by
      simp [teleCtx, ← hQ]
    have hent0 : teleEntry (liftArgTys ls) Q.length = R := by
      simp [teleEntry, ← hQ]
    have hnode (i : Nat) (hi : i < g.length) :
        Interp Δ Q.reverse R (Subst.dflt.consList p) (Valuation.ofList xs) (dom [i]) ∧
        (dom [i]).HasType Δ .type ∧
        (dom [i]).Slot Δ (R.subst (Subst.dflt.consList p)) g[i].tm g[i].inp.T := by
      have hf := TShape.follow_lam_head (A := A) hi
      have h1 := hd [i] [] _ (by simpa using hf) (by simpa using hlenQ)
      have h2 := hs [i] [] _ (by simpa using hf) (by simpa using hlenQ)
      simp only [List.length_nil, Nat.add_zero, List.map_nil, List.append_nil, hctx0, hent0]
        at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨D, hDI, hDt, hDw, hDle⟩ := dom_join hΔ hQctx hR hp2 hwρ
      (T' := R.subst (Subst.dflt.consList p)) ((List.range g.length).map fun i => dom [i])
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hI, ht, hsl⟩ := hnode i (List.mem_range.1 hi)
        exact ⟨hI, ht, hsl.2⟩)
    have hNV : ∀ e ∈ g, D.Named Δ e.inp.T e.tm := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (hnode i hi).2.2.1.mono_r hΔ
        (hDle _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) hDt
    have hwf' : Shape.WF (n := n+1) Δ (.lam (R.subst (Subst.dflt.consList p)) g) :=
      ⟨hw.1, hw.2.1, hw.2.2.1.retype hA, hA.refl_r⟩
    -- the entries' codes, by recursion
    have hcodes : ∀ e ∈ g, ∃ c', Interp Δ (R :: Q.reverse) (.foralls Rs (.bvar 3))
        ((Subst.dflt.consList p).cons e.tm) ((Valuation.ofList xs).push e.inp.T) c' ∧
        e.out.T.HasType Δ c' ∧ c'.HasType Δ .type ∧
        c'.WF Δ ((VExpr.foralls Rs (.bvar 3)).subst ((Subst.dflt.consList p).cons e.tm)) ∧
        c'.Named Δ e.out.T (VExpr.app (VExpr.appN (.const ``Quot.lift ls) p) e.tm) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have ⟨_, htm, hinp, hout⟩ := hw.2.2.1.1 g[i] (List.getElem_mem hi)
      have hxs' : ∀ x ∈ xs ++ [g[i].inp.T], x.WF Δ := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hxs x hx
        · cases List.mem_singleton.1 hx; exact hinp
      have hlen1 (pre : List (Entry TShape)) :
          Q.length + (pre.length + 1) = (Q ++ [R]).length + pre.length := by simp; omega
      have hf' {path : List Nat} {es : List (Entry TShape)} (hf : g[i].out.T.follow path = some es) :
          (Shape.T (n := n+1) (.lam A g)).follow (i :: path) =
            some (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: es) := by
        rw [TShape.follow_lam_cons hi, hf]; rfl
      obtain ⟨a, haI, hat, haw, han⟩ := liftCode hΔ Rs (Q ++ [R]) hQ'
        (p := p ++ [g[i].tm]) (xs := xs ++ [g[i].inp.T]) (m := g[i].out.T)
        (dom := fun path => dom (i :: path)) (dcod := fun path => dcod (i :: path))
        (hp.snoc hR (hA.defeqDF htm)) hxs' hout (hg _ (List.getElem_mem hi))
        (fun path pre e' hf hl => by
          have := hd (i :: path) (_ :: pre) e' (hf' hf) (by simp at hl ⊢; omega)
          simp only [List.length_cons, List.map_cons] at this
          rw [hlen1] at this
          simpa using this)
        (fun path pre e' hf hl => by
          have := hs (i :: path) (_ :: pre) e' (hf' hf) (by simp at hl ⊢; omega)
          simp only [List.length_cons, List.map_cons] at this
          rw [hlen1] at this
          simpa using this)
        (fun path es hf hl => by
          have := hc (i :: path) (_ :: es) (hf' hf) (by simp at hl ⊢; omega)
          simpa using this)
        (fun path es hf hl => by
          have := hcs (i :: path) (_ :: es) (hf' hf) (by simp at hl ⊢; omega)
          rw [TShape.leafOf_cons] at this
          simpa using this)
      refine ⟨a, ?_, han.hasType, hat, ?_, ?_⟩
      · have := haI
        rwa [List.reverse_append, Subst.consList_concat, Valuation.ofList_concat] at this
      · have := haw
        rwa [Subst.consList_concat] at this
      · rwa [appN_append_singleton] at han
    obtain ⟨k, dk, f, hPi, hty, -, hinP, hcodes', hcan⟩ :=
      lam_pi_code' (Q := fun e c' => c'.Named Δ e.out.T
          (VExpr.app (VExpr.appN (.const ``Quot.lift ls) p) e.tm))
        hQctx hR hB hΔ hp2 hwρ hDI hDt hDw hwf' hNV (fun hle hty hq => hq.mono_r hΔ hle hty)
        hcodes
    have hle : (Shape.T (n := n+1) (.lam A g)).LE Δ
        (Shape.T (n := n+1) (.lam (R.subst (Subst.dflt.consList p)) g)) :=
      TShape.LE.T.2 ⟨.refl hw.2.2.1, hw.1, hw.2.1, hA, hw.2.2.2⟩
    have hty' := hty.mono_l hΔ hle
    refine ⟨_, hPi, hty.isType, hcan, ?_⟩
    obtain ⟨cs₀, hcsmap, hcsall⟩ := List.exists_pairs (β := TShape)
      (P := fun (e : Entry (Shape n)) (c' : TShape) =>
        TEvaluates Δ f (R.subst (Subst.dflt.consList p)) e.tm e.inp.T c' ∧
          TShape.Named Δ c' e.out.T (VExpr.app (VExpr.appN (.const ``Quot.lift ls) p) e.tm))
      (fun e he => by obtain ⟨c', hc', _, hdc⟩ := hcodes' e he; exact ⟨c', hc', hdc⟩)
    have hcsg : ∀ q ∈ cs₀, q.1 ∈ g := fun q hq => hcsmap ▸ List.mem_map.2 ⟨q, hq, rfl⟩
    refine .pi (cs := cs₀.map fun q => ((⟨q.1.tm, q.1.inp.T, q.1.out.T⟩ : Entry TShape), q.2))
      hty' ?_ (fun pq hpq => ?_) (fun pq hpq => ?_) (fun pq hpq => ?_)
    · show g.map (fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) = _
      rw [← hcsmap]; simp [List.map_map, Function.comp_def]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact hinP q.1 (hcsg q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).2

/-- **A curried `Quot.lift` shape is hereditarily typed at an approximant of its type**, and names
the constant. -/
theorem liftConst_named {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape} {dom dcod : List Nat → TShape}
    {wa} (D : LiftData Δ ls ul cs dom dcod wa) {σ₀ ρ₀} :
    ∃ a, Interp Δ [] (.foralls (liftArgTys ls) (.bvar 3)) σ₀ ρ₀ a ∧
      a.HasType Δ .type ∧ a.WF Δ (VExpr.foralls (liftArgTys ls) (.bvar 3)) ∧
      a.Named Δ cs (VExpr.const ``Quot.lift ls) := by
  have hne : ∀ {es : List (Entry TShape)}, es.length = (liftArgTys ls).length → es ≠ [] := by
    intro es hl h; subst h; rw [length_liftArgTys] at hl; cases hl
  obtain ⟨a, haI, hat, haw, han⟩ := liftCode hq hls hl hΔ _ [] rfl (p := []) (xs := [])
    (dom := dom) (dcod := dcod) ArgsEq.nil (by simp) D.wf D.curried
    (fun path pre e hf hl => by simpa using D.domI path pre e hf (by simpa using hl))
    (fun path pre e hf hl => by simpa using D.domSlot path pre e hf (by simpa using hl))
    (fun path es hf hl => by simpa using D.codI path es hf (by simpa using hl))
    (fun path es hf hl => by
      have hl' : es.length = (liftArgTys ls).length := by simpa using hl
      rw [TShape.leafOf_ne_nil _ (hne hl')]
      simpa using D.codSlot path es hf hl')
  obtain ⟨_, hpi⟩ := (hq.lift_typed hl (by simp [hls])).LisType (show ⊢ ([] : List VExpr) from trivial)
  have hcl : (VExpr.foralls (liftArgTys ls) (.bvar 3)).ClosedN :=
    VEnv.IsDefEq.closedN henv hpi trivial
  refine ⟨a, (haI.nil_stage hΔ hpi : Interp Δ [] _ σ₀ ρ₀ a), hat, ?_, han⟩
  have := haw
  change TShape.WF Δ a ((VExpr.foralls (liftArgTys ls) (.bvar 3)).subst Subst.dflt)
    at this
  rwa [hcl.subst_eq Subst.Fixes.zero] at this

end

end Lean4Lean.Labelled
