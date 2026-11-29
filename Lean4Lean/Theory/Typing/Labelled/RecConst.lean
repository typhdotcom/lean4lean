import Lean4Lean.Theory.Typing.Labelled.CtorConst

/-! # The recursor's interpretation, at its type

A curried recursor shape (`Interp.recConst`) is hereditarily typed at a Π-code read along its
telescope, built as for a constructor (`ctorCode`); at the end of a full path the code is the
leaf's own (`dcod`), an approximant of the recursor's conclusion at the path's arguments. The
recursor's declared type is literally that telescope (`recType_eq`), so this is the semantic typing
the `constDF` rule asks of it. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel}
  (hr : RecSpecG rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
include hr hls hlen

/-- **The code a curried recursor shape is hereditarily typed at**, along the rest of the
telescope after the arguments `p` and inputs `xs`. -/
theorem recCode {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = recArgTys d j Tj ls → ∀ {p : List VExpr} {xs : List TShape}
      {m : TShape} {dom dcod : List Nat → TShape},
      ArgsEq Δ Q p p → (∀ x ∈ xs, x.WF Δ) → m.WF Δ →
      CurriedI (fun _ _ _ _ => True) Δ p xs Rs m →
      (∀ path pre e, m.follow path = some (pre ++ [e]) →
        Q.length + pre.length < (recArgTys d j Tj ls).length →
        Interp Δ (teleCtx (recArgTys d j Tj ls) (Q.length + pre.length))
          (teleEntry (recArgTys d j Tj ls) (Q.length + pre.length))
          (Subst.dflt.consList (p ++ pre.map (·.tm))) (Valuation.ofList (xs ++ pre.map (·.inp)))
          (dom path)) →
      (∀ path pre e, m.follow path = some (pre ++ [e]) →
        Q.length + pre.length < (recArgTys d j Tj ls).length →
        (dom path).HasType Δ .type ∧
        (dom path).Slot Δ ((teleEntry (recArgTys d j Tj ls) (Q.length + pre.length)).subst
          (Subst.dflt.consList (p ++ pre.map (·.tm)))) e.tm e.inp) →
      (∀ path es, m.follow path = some es → Q.length + es.length = (recArgTys d j Tj ls).length →
        Interp Δ (recArgTys d j Tj ls).reverse (recCod d j Tj)
          (Subst.dflt.consList (p ++ es.map (·.tm))) (Valuation.ofList (xs ++ es.map (·.inp)))
          (dcod path)) →
      (∀ path es, m.follow path = some es → Q.length + es.length = (recArgTys d j Tj ls).length →
        (dcod path).HasType Δ .type ∧
        (dcod path).Slot Δ ((recCod d j Tj).subst (Subst.dflt.consList (p ++ es.map (·.tm))))
          (VExpr.appN (.const rn ls) (p ++ es.map (·.tm))) (m.leafOf es)) →
      ∃ a : TShape, Interp Δ Q.reverse (.foralls Rs (recCod d j Tj))
          (Subst.dflt.consList p) (Valuation.ofList xs) a ∧
        a.HasType Δ .type ∧
        a.WF Δ ((VExpr.foralls Rs (recCod d j Tj)).subst (Subst.dflt.consList p)) ∧
        a.Named Δ m (VExpr.appN (.const rn ls) p)
  | [], Q, hQ, p, xs, m, dom, dcod, _, _, _, _, _, _, hc, hcs => by
    simp only [List.append_nil] at hQ; subst hQ
    have h1 := hc [] [] rfl (by simp)
    obtain ⟨h2, h3⟩ := hcs [] [] rfl (by simp)
    simp only [List.map_nil, List.append_nil] at h1 h2 h3
    exact ⟨_, h1, h2, h3.2, h3.1⟩
  | R :: Rs, Q, hQ, p, xs, m, dom, dcod, hp, hxs, hw, hm, hd, hs, hc, hcs => by
    have hTs : ⊢ (recArgTys d j Tj ls).reverse := hr.tele' hls
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hQ' : (Q ++ [R]) ++ Rs = recArgTys d j Tj ls := by simp [← hQ]
    have hQctx : ⊢ Q.reverse := by
      have : OnCtx (Rs.reverse ++ R :: Q.reverse) (LModel.env.IsType LModel.U) := by
        simpa [← hQ] using hTs
      exact (onCtx_append_right this).1
    have hwρ : (Valuation.ofList xs).WF Δ Q.reverse := Valuation.ofList_wf hxs
    have hp2 := hp.2.2
    have hlenQ : Q.length < (recArgTys d j Tj ls).length := by rw [← hQ]; simp
    rcases hm with hb | ⟨n, A, g, rfl, hA, hg⟩
    · obtain ⟨k, x⟩ := m; have : x = .bot := hb; subst this
      exact ⟨.bot, .bot, .bot (.sort rfl), TShape.WF.bot (n := 0),
        TShape.Named.bot (.bot (.bot (.sort rfl)))⟩
    -- the rest of the telescope is a type over `R`
    obtain ⟨ur, hcod⟩ := hr.cod
    have hcod' : (recArgTys d j Tj ls).reverse ⊢ recCod d j Tj : .sort (ur.inst ls) := by
      have := hcod.instL hls
      rwa [recCod_instL, List.map_reverse] at this
    obtain ⟨v, hB⟩ := foralls_typed Rs (Γ := R :: Q.reverse)
      (by simpa [← hQ] using hTs) (by simpa [← hQ] using hcod')
    have hctx0 : teleCtx (recArgTys d j Tj ls) Q.length = Q.reverse := by
      simp [teleCtx, ← hQ]
    have hent0 : teleEntry (recArgTys d j Tj ls) Q.length = R := by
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
    have hcodes : ∀ e ∈ g, ∃ c', Interp Δ (R :: Q.reverse) (.foralls Rs (recCod d j Tj))
        ((Subst.dflt.consList p).cons e.tm) ((Valuation.ofList xs).push e.inp.T) c' ∧
        e.out.T.HasType Δ c' ∧ c'.HasType Δ .type ∧
        c'.WF Δ ((VExpr.foralls Rs (recCod d j Tj)).subst ((Subst.dflt.consList p).cons e.tm)) ∧
        c'.Named Δ e.out.T (VExpr.app (VExpr.appN (.const rn ls) p) e.tm) := by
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
      obtain ⟨a, haI, hat, haw, han⟩ := recCode hΔ Rs (Q ++ [R]) hQ'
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
          (VExpr.app (VExpr.appN (.const rn ls) p) e.tm))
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
          TShape.Named Δ c' e.out.T (VExpr.app (VExpr.appN (.const rn ls) p) e.tm))
      (fun e he => by obtain ⟨c', hc', _, hdc⟩ := hcodes' e he; exact ⟨c', hc', hdc⟩)
    have hcsg : ∀ q ∈ cs₀, q.1 ∈ g := fun q hq => hcsmap ▸ List.mem_map.2 ⟨q, hq, rfl⟩
    refine .pi (cs := cs₀.map fun q => ((⟨q.1.tm, q.1.inp.T, q.1.out.T⟩ : Entry TShape), q.2))
      hty' ?_ (fun pq hpq => ?_) (fun pq hpq => ?_) (fun pq hpq => ?_)
    · show g.map (fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) = _
      rw [← hcsmap]; simp [List.map_map, Function.comp_def]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact hinP q.1 (hcsg q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).2

/-- **A curried recursor shape is hereditarily typed at an approximant of its type**, and names
the constant. -/
theorem recConst_named {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape} {dom dcod : List Nat → TShape}
    {wq wc wfs} (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) {σ₀ ρ₀} :
    ∃ a, Interp Δ [] (.foralls (recArgTys d j Tj ls) (recCod d j Tj)) σ₀ ρ₀ a ∧
      a.HasType Δ .type ∧ a.WF Δ (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)) ∧
      a.Named Δ cs (VExpr.const rn ls) := by
  have hne : ∀ {es : List (Entry TShape)}, es.length = (recArgTys d j Tj ls).length → es ≠ [] := by
    intro es hl h; subst h; have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls); simp at hl
    omega
  obtain ⟨a, haI, hat, haw, han⟩ := recCode hr hls hlen hΔ _ [] rfl (p := []) (xs := [])
    (dom := dom) (dcod := dcod) ArgsEq.nil (by simp) D.wf D.curried
    (fun path pre e hf hl => by simpa using D.domI path pre e hf (by simpa using hl))
    (fun path pre e hf hl => by simpa using D.domSlot path pre e hf (by simpa using hl))
    (fun path es hf hl => by simpa using D.codI path es hf (by simpa using hl))
    (fun path es hf hl => by
      have hl' : es.length = (recArgTys d j Tj ls).length := by simpa using hl
      rw [TShape.leafOf_ne_nil _ (hne hl')]
      simpa using D.codSlot path es hf hl')
  obtain ⟨_, hpi⟩ := (hr.const_typed hls hlen).LisType (show ⊢ ([] : List VExpr) from trivial)
  have hcl : (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).ClosedN :=
    VEnv.IsDefEq.closedN henv hpi trivial
  refine ⟨a, (haI.nil_stage hΔ hpi : Interp Δ [] _ σ₀ ρ₀ a), hat, ?_, han⟩
  have := haw
  change TShape.WF Δ a ((VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).subst Subst.dflt)
    at this
  rwa [hcl.subst_eq Subst.Fixes.zero] at this

theorem recType_instL :
    (d.recType d.recLevels d.motiveLevel j Tj).instL ls =
      .foralls (recArgTys d j Tj ls) (recCod d j Tj) := by
  rw [recType_eq, instL_foralls, recCod_instL]; rfl

end

end Lean4Lean.Labelled
