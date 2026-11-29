import Lean4Lean.Theory.Typing.Labelled.Sound

/-! # The type former's interpretation, at its type

A curried shape is hereditarily typed at a Π-code read along its telescope, given codes for its
full paths' leaves (`curriedCode`): at each node the domain code is the join of the node's
per-entry witnesses, and the codomain graph has one code per entry, built by recursion. A
type-former shape (`Interp.indConst`) ends in inductive shapes typed at the block's sort
(`indConst_named`). This is the semantic typing the `constDF` rule asks of a type former, read at
the telescope form of its type (`indPi`); `LabelledSound.ind_type` moves it to the declared type.

The probe is a one-path shape with `⊥` inputs ending in the label-only inductive shape
(`indProbe`), and a saturated application offers what is below an inductive shape whose field code
approximates the field telescope at the arguments' approximants (`indOutF`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

theorem TShape.sort_le_sort {Δ : List VExpr} {k k'} {j : Univ} :
    (Shape.T (n := k) (.sort j)).LE Δ (Shape.T (n := k') (.sort j)) := by
  show Shape.LE Δ ((Shape.sort j).lift _) ((Shape.sort j).lift _)
  rw [Shape.lift_sort, Shape.lift_sort]; exact Shape.LE.refl Shape.WF.sort

/-- The type former's declared telescope at levels. -/
theorem IndSpec.pi_defeq {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) : ∃ A, [] ⊢ T.type.instL ls ≡ indPi d T ls : A := by
  obtain ⟨_, h⟩ := hT.defeq
  have := h.instL hls
  rw [instL_foralls'] at this
  exact ⟨_, this⟩

/-- A telescope ending in a sort is a type. -/
theorem foralls_sort_typed {l : VLevel} (hl : l.WF LModel.U) :
    ∀ (Rs : List VExpr) {Γ : List VExpr}, ⊢ (Rs.reverse ++ Γ) →
      ∃ u, Γ ⊢ .foralls Rs (.sort l) : .sort u
  | [], _, _ => ⟨_, VEnv.HasType.sort hl⟩
  | R :: Rs, Γ, h => by
    have h' : ⊢ (Rs.reverse ++ R :: Γ) := by simpa using h
    obtain ⟨_, hB⟩ := foralls_sort_typed hl Rs h'
    obtain ⟨_, hR⟩ := (onCtx_append_right h').2
    exact ⟨_, .forallEDF hR hB⟩

theorem inst_lift_consList {B a : VExpr} {p : List VExpr} :
    (B.subst (Subst.dflt.consList p).lift).inst a = B.subst (Subst.dflt.consList (p ++ [a])) := by
  rw [inst_lift_cons, Subst.consList_concat]

/-- An entry of a telescope at any level bound is a type over the entries before it. -/
theorem tele_entry' {U' : Nat} {Q Rs : List VExpr} {R : VExpr}
    (h : OnCtx (Q ++ R :: Rs).reverse (LModel.env.IsType U')) :
    ∃ u, LModel.env.HasType U' Q.reverse R (.sort u) := by
  have : OnCtx (Rs.reverse ++ R :: Q.reverse) (LModel.env.IsType U') := by simpa using h
  exact (onCtx_append_right this).2

theorem Valuation.ofList_concat (xs : List TShape) (x : TShape) :
    Valuation.ofList (xs ++ [x]) = (Valuation.ofList xs).push x := by
  funext i; cases i <;> simp [Valuation.ofList, Valuation.push]

/-- **Joining a node's witnesses.** Finitely many approximants of a type, each a type naming
`T'`, have a join above them that is again one. -/
theorem dom_join {Δ Γ : List VExpr} (hΔ : ⊢ Δ) (hΓ : ⊢ Γ) {A : VExpr} {u : VLevel}
    (hA : Γ ⊢ A : .sort u) {σ ρ} (W : SubstEq Δ σ σ Γ) (hwρ : ρ.WF Δ Γ) {T' : VExpr} :
    ∀ (L : List TShape), (∀ x ∈ L, Interp Δ Γ A σ ρ x ∧ x.HasType Δ .type ∧ x.WF Δ T') →
      ∃ D, Interp Δ Γ A σ ρ D ∧ D.HasType Δ .type ∧ D.WF Δ T' ∧ ∀ x ∈ L, x.LE Δ D
  | [], _ => ⟨TShape.bot, .bot, .bot (.sort rfl), TShape.WF.bot (n := 0), nofun⟩
  | x :: L, h => by
    obtain ⟨D, hD, hDt, hDw, hle⟩ := dom_join hΔ hΓ hA W hwρ L fun y hy => h y (.tail _ hy)
    obtain ⟨hx, hxt, hxw⟩ := h x (.head _)
    obtain ⟨hc, hj⟩ := (hA.dir hΓ).1.join hΔ W hwρ hx hD
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hxw.forget hDw.forget hc
    refine ⟨_, hj, hxt.join_sort' hΔ rfl hDt hc, hxw.join hΔ hc hDw, fun y hy => ?_⟩
    cases hy with
    | head => exact hl₁
    | tail _ hy => exact (hle y hy).trans hΔ hl₂

/-- **The code a curried shape is hereditarily typed at**, along the rest of the telescope `Ts`
after the arguments `p` and inputs `xs`, given a code at the final type `B` for each full path's
leaf. At each node the domain code is the join of the node's per-entry witnesses, and the
codomain graph has one code per entry, built by recursion. -/
theorem curriedCode {Ts : List VExpr} {B : VExpr} {hed : Option VExpr} (hTs : ⊢ Ts.reverse) {v : VLevel}
    (hB : Ts.reverse ⊢ B : .sort v) {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {p : List VExpr} {xs : List TShape}
      {m : TShape} {dom : List Nat → TShape},
      ArgsEq Δ Q p p → (∀ x ∈ xs, x.WF Δ) → m.WF Δ → CurriedI out Δ p xs Rs m →
      (∀ path pre e, m.follow path = some (pre ++ [e]) → pre.length < Rs.length →
        Interp Δ (teleCtx Ts (Q.length + pre.length)) (teleEntry Ts (Q.length + pre.length))
          (Subst.dflt.consList (p ++ pre.map (·.tm))) (Valuation.ofList (xs ++ pre.map (·.inp)))
          (dom path)) →
      (∀ path pre e, m.follow path = some (pre ++ [e]) → pre.length < Rs.length →
        (dom path).HasType Δ .type ∧
        (dom path).Slot Δ ((teleEntry Ts (Q.length + pre.length)).subst
          (Subst.dflt.consList (p ++ pre.map (·.tm)))) e.tm e.inp) →
      (∀ path es, m.follow path = some es → es.length = Rs.length →
        ∃ a, Interp Δ Ts.reverse B (Subst.dflt.consList (p ++ es.map (·.tm)))
            (Valuation.ofList (xs ++ es.map (·.inp))) a ∧ a.HasType Δ .type ∧
          a.WF Δ (B.subst (Subst.dflt.consList (p ++ es.map (·.tm)))) ∧
          a.Named Δ (m.leafOf es) (hed.map (VExpr.appN · (p ++ es.map (·.tm))))) →
      ∃ a : TShape, Interp Δ Q.reverse (.foralls Rs B) (Subst.dflt.consList p)
          (Valuation.ofList xs) a ∧ a.HasType Δ .type ∧
        a.WF Δ ((VExpr.foralls Rs B).subst (Subst.dflt.consList p)) ∧
        a.Named Δ m (hed.map (VExpr.appN · p)) ∧
        a.Chain Δ (fun pre => (teleEntry Ts (Q.length + pre.length)).subst
          (Subst.dflt.consList (p ++ pre))) [] m Rs.length
  | [], Q, hQ, p, xs, m, dom, hp, _, hw, hm, _, _, hleaf => by
    simp only [List.append_nil] at hQ; subst hQ
    obtain ⟨a, h1, h2, h3, h4⟩ := hleaf [] [] rfl rfl
    simp only [List.map_nil, List.append_nil, TShape.leafOf, List.getLast?_nil] at h1 h3 h4
    exact ⟨a, h1, h2, h3, h4, fun _ _ _ hl _ hi => absurd (Nat.lt_of_lt_of_le hi hl)
      (Nat.not_lt_zero _)⟩
  | R :: Rs, Q, hQ, p, xs, m, dom, hp, hxs, hw, hm, hd, hs, hleaf => by
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hQ' : (Q ++ [R]) ++ Rs = Ts := by simp [← hQ]
    have hQctx : ⊢ Q.reverse := by
      have : OnCtx (Rs.reverse ++ R :: Q.reverse) (LModel.env.IsType LModel.U) := by
        simpa [← hQ] using hTs
      exact (onCtx_append_right this).1
    have hwρ : (Valuation.ofList xs).WF Δ Q.reverse := Valuation.ofList_wf hxs
    have hp2 := hp.2.2
    rcases hm with hb | ⟨n, A, g, rfl, hA, hg⟩
    · obtain ⟨k, x⟩ := m; have : x = .bot := hb; subst this
      refine ⟨.bot, .bot, .bot (.sort rfl), TShape.WF.bot (n := 0),
        TShape.Named.bot (.bot (.bot (.sort rfl))), fun _ es hf _ i hi => ?_⟩
      cases TShape.follow_bot_eq hf; cases hi
    -- the rest of the telescope is a type over `R`
    obtain ⟨v', hBR⟩ := foralls_typed Rs (Γ := R :: Q.reverse)
      (by simpa [← hQ] using hTs) (by simpa [← hQ] using hB)
    have hctx0 : teleCtx Ts Q.length = Q.reverse := by simp [teleCtx, ← hQ]
    have hent0 : teleEntry Ts Q.length = R := by simp [teleEntry, ← hQ]
    -- the node's witnesses, one per entry
    have hnode (i : Nat) (hi : i < g.length) :
        Interp Δ Q.reverse R (Subst.dflt.consList p) (Valuation.ofList xs) (dom [i]) ∧
        (dom [i]).HasType Δ .type ∧
        (dom [i]).Slot Δ (R.subst (Subst.dflt.consList p)) g[i].tm g[i].inp.T := by
      have hf := TShape.follow_lam_head (A := A) hi
      have h1 := hd [i] [] _ (by simpa using hf) (by simp)
      have h2 := hs [i] [] _ (by simpa using hf) (by simp)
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
    have hcodes : ∀ e ∈ g, ∃ c', Interp Δ (R :: Q.reverse) (.foralls Rs B)
        ((Subst.dflt.consList p).cons e.tm) ((Valuation.ofList xs).push e.inp.T) c' ∧
        e.out.T.HasType Δ c' ∧ c'.HasType Δ .type ∧
        c'.WF Δ ((VExpr.foralls Rs B).subst ((Subst.dflt.consList p).cons e.tm)) ∧
        (c'.Named Δ e.out.T (hed.map fun h => VExpr.app (VExpr.appN h p) e.tm) ∧
          c'.Chain Δ (fun pre => (teleEntry Ts (Q.length + pre.length)).subst
            (Subst.dflt.consList (p ++ pre))) [e.tm] e.out.T Rs.length) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have ⟨_, htm, hinp, hout⟩ := hw.2.2.1.1 g[i] (List.getElem_mem hi)
      have hxs' : ∀ x ∈ xs ++ [g[i].inp.T], x.WF Δ := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hxs x hx
        · cases List.mem_singleton.1 hx; exact hinp
      have hlen1 (pre : List (Entry TShape)) :
          Q.length + (pre.length + 1) = (Q ++ [R]).length + pre.length := by simp; omega
      have hfc {path es'} (hf : g[i].out.T.follow path = some es') :
          (Shape.T (n := n+1) (.lam A g)).follow (i :: path) =
            some (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: es') := by
        rw [TShape.follow_lam_cons hi, hf]; rfl
      obtain ⟨a, haI, hat, haw, han, hch⟩ := curriedCode hTs hB hΔ Rs (Q ++ [R]) hQ'
        (p := p ++ [g[i].tm]) (xs := xs ++ [g[i].inp.T]) (m := g[i].out.T)
        (dom := fun path => dom (i :: path))
        (hp.snoc hR (hA.defeqDF htm)) hxs' hout (hg _ (List.getElem_mem hi))
        (fun path pre e' hf hl => by
          have := hd (i :: path) (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: pre) e'
            (by rw [List.cons_append]; exact hfc hf) (by simpa using hl)
          simp only [List.length_cons, List.map_cons] at this
          rw [hlen1] at this
          simpa using this)
        (fun path pre e' hf hl => by
          have := hs (i :: path) (⟨g[i].tm, g[i].inp.T, g[i].out.T⟩ :: pre) e'
            (by rw [List.cons_append]; exact hfc hf) (by simpa using hl)
          simp only [List.length_cons, List.map_cons] at this
          rw [hlen1] at this
          simpa using this)
        (fun path es' hf hl => by
          have := hleaf (i :: path) _ (hfc hf) (by simp [hl])
          simp only [List.map_cons, TShape.leafOf_cons] at this
          simpa using this)
      refine ⟨a, ?_, han.hasType, hat, ?_, ?_, ?_⟩
      · have := haI
        rwa [List.reverse_append, Subst.consList_concat, Valuation.ofList_concat] at this
      · have := haw
        rwa [Subst.consList_concat] at this
      · cases hed <;> simpa [appN_append_singleton] using han
      · have e : (fun pre : List VExpr => (teleEntry Ts ((Q ++ [R]).length + pre.length)).subst
            (Subst.dflt.consList ((p ++ [g[i].tm]) ++ pre))) = fun x =>
            (fun pre : List VExpr => (teleEntry Ts (Q.length + pre.length)).subst
              (Subst.dflt.consList (p ++ pre))) ([g[i].tm] ++ x) := by
          funext x; simp [Nat.add_assoc, Nat.add_comm 1]
        rw [e] at hch
        simpa using TShape.Chain.shift (dt := fun pre : List VExpr =>
          (teleEntry Ts (Q.length + pre.length)).subst (Subst.dflt.consList (p ++ pre)))
          (pre₀ := [g[i].tm]) hch
    obtain ⟨k, dk, f, hPi, hty, -, hinP, hcodes', hcan⟩ :=
      lam_pi_code' (Q := fun e c' => c'.Named Δ e.out.T (hed.map fun h => VExpr.app (VExpr.appN h p) e.tm) ∧
          c'.Chain Δ (fun pre => (teleEntry Ts (Q.length + pre.length)).subst
            (Subst.dflt.consList (p ++ pre))) [e.tm] e.out.T Rs.length)
        hQctx hR hBR hΔ hp2 hwρ hDI hDt hDw hwf' hNV
        (fun hle hty hq => ⟨hq.1.mono_r hΔ hle hty, hq.2.mono hΔ hle hty⟩) hcodes
    have hle : (Shape.T (n := n+1) (.lam A g)).LE Δ
        (Shape.T (n := n+1) (.lam (R.subst (Subst.dflt.consList p)) g)) :=
      TShape.LE.T.2 ⟨.refl hw.2.2.1, hw.1, hw.2.1, hA, hw.2.2.2⟩
    have hty' := hty.mono_l hΔ hle
    refine ⟨_, hPi, hty.isType, hcan, ?_, ?_⟩
    rotate_left
    · -- the chain: the first entry is typed at the domain, and the rest are reached through it
      intro path es hf hl i hi
      cases path with
      | nil => cases hf; cases hi
      | cons j is =>
      rcases Nat.lt_or_ge j g.length with hj | hj
      rotate_left
      · simp only [TShape.follow, TShape.entries, Shape.graph, List.getElem?_map,
          List.getElem?_eq_none hj, Option.map_none] at hf
        cases hf
      rw [TShape.follow_lam_cons hj] at hf
      obtain ⟨es', hf', rfl⟩ := Option.map_eq_some_iff.1 hf
      obtain ⟨c', hev, -, -, hch⟩ := hcodes' g[j] (List.getElem_mem hj)
      have hlab : TyEq Δ (R.subst (Subst.dflt.consList p))
          ((teleEntry Ts (Q.length + ([] : List VExpr).length)).subst
            (Subst.dflt.consList (p ++ []))) := by
        simp only [List.length_nil, Nat.add_zero, List.append_nil, hent0]
        exact TyEq.refl (hR.Lsubst hΔ hp2)
      cases i with
      | zero =>
        exact ⟨_, .nil, hinP g[j] (List.getElem_mem hj), fun _ => by
          show TyEq Δ _ _; simpa using hlab⟩
      | succ i =>
        obtain ⟨q, hR', hN, hD⟩ := hch is es' hf' (by simp at hl; omega) i (by simpa using hi)
        exact ⟨q, .cons (by simpa using hlab) hev (by simpa using hR'), by simpa using hN,
          by simpa using hD⟩
    obtain ⟨cs₀, hcsmap, hcsall⟩ := List.exists_pairs (β := TShape)
      (P := fun (e : Entry (Shape n)) (c' : TShape) =>
        TEvaluates Δ f (R.subst (Subst.dflt.consList p)) e.tm e.inp.T c' ∧
          TShape.Named Δ c' e.out.T (hed.map fun h => VExpr.app (VExpr.appN h p) e.tm))
      (fun e he => by obtain ⟨c', hc', _, hdc⟩ := hcodes' e he; exact ⟨c', hc', hdc.1⟩)
    have hcsg : ∀ q ∈ cs₀, q.1 ∈ g := fun q hq => hcsmap ▸ List.mem_map.2 ⟨q, hq, rfl⟩
    refine .pi (cs := cs₀.map fun q => ((⟨q.1.tm, q.1.inp.T, q.1.out.T⟩ : Entry TShape), q.2))
      hty' ?_ (fun pq hpq => ?_) (fun pq hpq => ?_) (fun pq hpq => ?_)
    · show g.map (fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) = _
      rw [← hcsmap]; simp [List.map_map, Function.comp_def]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact hinP q.1 (hcsg q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq; exact (hcsall q hq).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpq
      cases hed <;> exact (hcsall q hq).2

section
variable {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {ls : List VLevel}
  (hT : IndSpec s d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
include hT hls hlen

theorem indLevel_wf : (d.level.inst ls).WF LModel.U := VLevel.WF.inst hls

/-- A full path's arguments are typed along the telescope. -/
theorem IndData.argsEq_full {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape} {dom fcs : List Nat → TShape}
    (D : IndData Δ s d T ls cs dom fcs) {path es} (hf : cs.follow path = some es)
    (hl : es.length = (indArgTys d T ls).length) :
    ArgsEq Δ (indArgTys d T ls) (es.map (·.tm)) (es.map (·.tm)) := by
  have : ArgsEq Δ ([] ++ (indArgTys d T ls).take es.length) ([] ++ es.map (·.tm))
      ([] ++ es.map (·.tm)) :=
    CurriedI.follow_argsEq' (hT.argTele hls) hΔ _ [] rfl ArgsEq.nil D.wf D.curried hf
      (Nat.le_of_eq hl)
  rwa [List.nil_append, List.nil_append, hl, List.take_of_length_le (Nat.le_refl _)] at this

/-- **A curried type-former shape is hereditarily typed at an approximant of its telescope**, and
names the constant: a full path's leaf is below an inductive shape whose field code is a type, so
it is typed at the block's sort. -/
theorem indConst_named {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape} {dom fcs : List Nat → TShape}
    (D : IndData Δ s d T ls cs dom fcs) {σ₀ ρ₀} :
    ∃ a, Interp Δ [] (indPi d T ls) σ₀ ρ₀ a ∧ a.HasType Δ .type ∧ a.WF Δ (indPi d T ls) ∧
      a.Named Δ cs (VExpr.const s ls) := by
  have hl0 := indLevel_wf hT hls hlen
  obtain ⟨a, haI, hat, haw, han, -⟩ := curriedCode (hT.argTele hls)
    (hB := VEnv.HasType.sort hl0) (hed := some (.const s ls)) hΔ _ [] rfl (p := []) (xs := [])
    (dom := dom) ArgsEq.nil (by simp) D.wf D.curried
    (fun path pre e hf hl => by simpa using D.domI path pre e hf hl)
    (fun path pre e hf hl => by simpa using D.domSlot path pre e hf hl)
    (fun path es hf hl => by
      obtain ⟨hfc, hleaf⟩ := D.leaf path es hf hl
      have hl' := hT.argsEq hls hlen (D.argsEq_full hT hls hlen hΔ hf hl)
      have hwa : (TShape.indAtomF s ls (es.map (·.tm)) (fcs path)).WF Δ :=
        TShape.indAtomF_wf hl' hfc.wf.1
      have hty : (TShape.indAtomF s ls (es.map (·.tm)) (fcs path)).HasType Δ
          (TShape.sort (Univ.mk (d.level.inst ls))) :=
        .ind hwa (fun d' t' h => by
          cases (hT.inducts.symm.trans h : some (d, t) = some (d', t')); exact Bool.le_refl _)
          hfc
      refine ⟨TShape.sort (Univ.mk (d.level.inst ls)), .sort (.refl trivial), .sort rfl,
        (TShape.WF.sort_iff (k := 0)).2 ⟨_, rfl, .refl (VEnv.HasType.sort hl0)⟩,
        .base (fun h => h) (hty.mono_l hΔ hleaf) ?_⟩
      rcases TShape.le_indAtomF hΔ hleaf with hb | ⟨k, ls', as', fc', he, hl'', -⟩
      · have hbw : ∀ {m : TShape} {o}, m.2 = .bot → m.WF Δ o := fun {m} {o} h => by
          obtain ⟨n, x⟩ := m; simp only at h; subst h; exact Shape.WF.bot_mem
        exact hbw hb
      · rw [he]
        have hw := hleaf.wf; rw [he] at hw
        exact ⟨hl''.refl_l, ⟨ls, es.map (·.tm), hl'', .inl rfl⟩, hw.2.2⟩)
  obtain ⟨_, hpi⟩ := foralls_sort_typed hl0 (indArgTys d T ls) (Γ := [])
    (by simpa using hT.argTele hls)
  have hcl : (indPi d T ls).ClosedN := VEnv.IsDefEq.closedN henv hpi trivial
  refine ⟨a, haI.nil_stage hΔ hpi, hat, ?_, han⟩
  change TShape.WF Δ a ((indPi d T ls).subst Subst.dflt) at haw
  rwa [hcl.subst_eq Subst.Fixes.zero] at haw

end

theorem ArgsEq.take {Δ Q Q' p p' q q' : List VExpr} (h : ArgsEq Δ (Q ++ Q') (p ++ p') (q ++ q'))
    (hp : p.length = Q.length) (hq : q.length = Q.length) : ArgsEq Δ Q p q := by
  obtain ⟨h1, h2, W⟩ := h
  simp only [List.length_append] at h1 h2
  refine ⟨hp, hq, ?_⟩
  rw [Subst.consList_append, Subst.consList_append, List.reverse_append] at W
  exact VEnv.Ctx.SubstEq.dropList (by omega) (by omega) W

theorem ArgsEq.last {Δ Q p q : List VExpr} {R a b : VExpr}
    (h : ArgsEq Δ (Q ++ [R]) (p ++ [a]) (q ++ [b])) :
    Δ ⊢ a ≡ b : R.subst (Subst.dflt.consList p) := by
  have W := h.2.2
  rw [Subst.consList_concat, Subst.consList_concat, List.reverse_append] at W
  cases W with | cons _ _ hh => exact hh

/-! ## The probe -/

/-- One entry per argument, each with input `⊥`, ending in the label-only shape. -/
def indProbe (s : Name) (ls : List VLevel) : List VExpr → List VExpr → List VExpr → TShape
  | R :: Rs, pre, a :: rest =>
    let c := indProbe s ls Rs (pre ++ [a]) rest
    Shape.T (n := c.1 + 1) (.lam (R.subst (Subst.dflt.consList pre)) [⟨a, .bot, c.2⟩])
  | _, pre, _ => TShape.indAtom s ls pre

theorem indProbe_nil {s : Name} {ls : List VLevel} {pre rest : List VExpr} :
    indProbe s ls [] pre rest = TShape.indAtom s ls pre := by cases rest <;> rfl

theorem indProbe_not_bot {s : Name} {ls : List VLevel} :
    ∀ (Rs pre rest : List VExpr), ¬ (indProbe s ls Rs pre rest).2.IsBot
  | [], _, _ => id
  | _ :: _, _, [] => id
  | _ :: Rs, pre, a :: rest => fun h =>
    indProbe_not_bot Rs (pre ++ [a]) rest (h _ (List.mem_singleton_self _))

/-- The probe's paths: every input is `⊥`, the labels are the arguments, and a full path ends in
the label-only shape. -/
theorem indProbe_follow {s : Name} {ls : List VLevel} :
    ∀ (Rs pre rest : List VExpr) {path : List Nat} {es : List (Entry TShape)},
      rest.length = Rs.length → (indProbe s ls Rs pre rest).follow path = some es →
      (∀ e ∈ es, e.inp.2 = .bot) ∧ es.map (·.tm) = rest.take es.length ∧
        (es.length = Rs.length →
          (indProbe s ls Rs pre rest).leafOf es = TShape.indAtom s ls (pre ++ rest))
  | [], pre, rest, path, es, hr, hf => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    rw [indProbe_nil] at hf ⊢
    cases path with
    | nil =>
      cases hf
      exact ⟨(fun _ h => nomatch h), rfl, fun _ => by rw [List.append_nil]; rfl⟩
    | cons i is => exact nomatch hf
  | R :: Rs, pre, [], _, _, hr, _ => nomatch hr
  | R :: Rs, pre, a :: rest, path, es, hr, hf => by
    have hr' : rest.length = Rs.length := Nat.succ.inj hr
    cases path with
    | nil =>
      cases hf
      exact ⟨(fun _ h => nomatch h), rfl, fun h => nomatch h⟩
    | cons i is =>
      have hf' := hf
      rw [indProbe] at hf'
      cases i with
      | succ i => exact nomatch hf'
      | zero =>
        rw [TShape.follow_lam_cons (Nat.zero_lt_one)] at hf'
        obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.1 hf'
        obtain ⟨h1, h2, h3⟩ := indProbe_follow Rs (pre ++ [a]) rest hr' hes'
        refine ⟨fun e he => ?_, ?_, fun hl => ?_⟩
        · rcases List.mem_cons.1 he with rfl | he
          · rfl
          · exact h1 e he
        · show a :: es'.map (·.tm) = (a :: rest).take (es'.length + 1)
          rw [List.take_succ_cons, h2]
        · rw [indProbe, TShape.leafOf_cons]
          change (indProbe s ls Rs (pre ++ [a]) rest).leafOf es' = _
          rw [h3 (Nat.succ.inj hl), List.append_assoc, List.singleton_append]

section
variable {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {ls : List VLevel}
  (hT : IndSpec s d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
include hT hls hlen

theorem indProbe_spec :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = indArgTys d T ls → rest.length = Rs.length →
      pre.length = Q.length → ∀ {Δ xs}, ⊢ Δ →
      ArgsEq Δ (indArgTys d T ls) (pre ++ rest) (pre ++ rest) →
      (indProbe s ls Rs pre rest).WF Δ ∧
        CurriedI (fun _ _ _ _ => True) Δ pre xs Rs (indProbe s ls Rs pre rest)
  | [], Q, pre, rest, hQ, hr, hp, Δ, xs, hΔ, hargs => by
    simp only [List.append_nil] at hQ; subst hQ
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    simp only [List.append_nil] at hargs
    have hl := hT.argsEq hls hlen hargs
    exact ⟨TShape.WF.indAtom hl, trivial⟩
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, Δ, xs, hΔ, hargs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hT.argTele hls)
    have hQ' : (Q ++ [R]) ++ Rs = indArgTys d T ls := by simp [← hQ]
    have hargs' : ArgsEq Δ (indArgTys d T ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hargs
    have hpa : ArgsEq Δ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hargs').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have hRp := hR.Lsubst hΔ (hpa.take hp hp).2.2
    obtain ⟨hw, -⟩ := indProbe_spec Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hΔ
      (xs := xs) hargs'
    refine ⟨⟨by simp, fun e he => ?_, ⟨fun e he => ?_, fun e he e' he' Θ τ hΘ W _ _ => ?_⟩,
      .refl hRp⟩, .inr ⟨_, _, _, rfl, .refl hRp, fun e he => ?_⟩⟩
    · cases List.mem_singleton.1 he; exact indProbe_not_bot Rs (pre ++ [a]) rest
    · cases List.mem_singleton.1 he; exact ⟨.refl hRp, ha, Shape.WF.bot_mem, hw⟩
    · cases List.mem_singleton.1 he; cases List.mem_singleton.1 he'
      exact (hw.subst hΘ W).coherent
    · cases List.mem_singleton.1 he
      exact (indProbe_spec Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hΔ hargs').2
  | _ :: _, _, _, [], _, hr, _, _, _, _, _ => nomatch hr

/-- **The probe is a type-former shape**, with `⊥` witnesses throughout. -/
theorem indProbe_data {Δ : List VExpr} (hΔ : ⊢ Δ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (hall : ArgsEq Δ (indArgTys d T ls) args args) :
    IndData Δ s d T ls (indProbe s ls (indArgTys d T ls) [] args) (fun _ => TShape.bot)
      (fun _ => TShape.bot) := by
  have hall' : ArgsEq Δ (indArgTys d T ls) ([] ++ args) ([] ++ args) := by simpa using hall
  obtain ⟨hw, hc⟩ := indProbe_spec hT hls hlen _ [] [] args rfl hargs rfl hΔ (xs := []) hall'
  have hbot : TShape.HasType Δ TShape.bot .type := .bot (.sort rfl)
  refine ⟨hc, hw, fun _ _ _ _ _ => .bot,
    fun path pre e hf _ => ⟨hbot, ?_, TShape.WF.bot (n := 0)⟩,
    fun _ _ _ _ => .bot, fun path es hf hl => ⟨hbot, ?_⟩⟩
  · obtain ⟨h1, -, -⟩ := indProbe_follow _ [] args hargs hf
    exact .bot_subject (h1 e (by simp)) (.bot_bot (h1 e (by simp)))
  · obtain ⟨-, h2, h3⟩ := indProbe_follow _ [] args hargs hf
    rw [h3 hl, h2, hl, ← hargs, List.take_of_length_le (Nat.le_refl _), List.nil_append]
    exact .refl (TShape.WF.indAtom (hT.argsEq hls hlen hall))

/-- The probe approximates the application it was built from, at the identity stage. -/
theorem indProbe_interp {Γ : List VExpr} (hΓ : ⊢ Γ) {ρ} :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = indArgTys d T ls → rest.length = Rs.length →
      pre.length = Q.length → ArgsEq Γ (indArgTys d T ls) (pre ++ rest) (pre ++ rest) →
      Interp Γ Γ (.appN (.const s ls) pre) .id ρ (indProbe s ls Rs pre rest) →
      Interp Γ Γ (.appN (.const s ls) (pre ++ rest)) .id ρ (TShape.indAtom s ls (pre ++ rest))
  | [], _, pre, rest, _, hr, _, _, h => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    rw [indProbe_nil] at h; simpa using h
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, hall, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = indArgTys d T ls := by simp [← hQ]
    have hall' : ArgsEq Γ (indArgTys d T ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    obtain ⟨_, hAty⟩ := ha.LisType hΓ
    have hstep : Interp Γ Γ (.appN (.const s ls) (pre ++ [a])) .id ρ
        (indProbe s ls Rs (pre ++ [a]) rest) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := indProbe_spec hT hls hlen (xs := []) Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr
          (by simp [hp]) hΓ hall'
      refine .app (x := Shape.T (n := (indProbe s ls Rs (pre ++ [a]) rest).1) .bot) h .bot ?_
        (.refl hw) ?_
      · refine .entry _ (List.mem_singleton_self _) ?_ (.refl TShape.WF.bot)
        rw [subst_id]; exact .refl hAty ha
      · exact .of_typed ha (by rw [subst_id]; exact .refl hAty)
    have := indProbe_interp hΓ Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hall' hstep
    simpa using this
  | _ :: _, _, _, [], _, hr, _, _, _ => nomatch hr



/-- The probe approximates the application it was built from, at any typed stage. -/
theorem indProbe_interp_at {Γ Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} (W : SubstEq Δ σ σ Γ) :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = indArgTys d T ls → rest.length = Rs.length →
      pre.length = Q.length → ArgsEq Γ (indArgTys d T ls) (pre ++ rest) (pre ++ rest) →
      Interp Δ Γ (.appN (.const s ls) pre) σ ρ
        (indProbe s ls Rs (pre.map (·.subst σ)) (rest.map (·.subst σ))) →
      Interp Δ Γ (.appN (.const s ls) (pre ++ rest)) σ ρ
        (TShape.indAtom s ls ((pre ++ rest).map (·.subst σ)))
  | [], _, pre, rest, _, hr, _, _, h => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    rw [indProbe_nil] at h; simpa using h
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, hall, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = indArgTys d T ls := by simp [← hQ]
    have hall' : ArgsEq Γ (indArgTys d T ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have haσ := ha.Lsubst hΔ W
    rw [subst_consList_map] at haσ
    obtain ⟨_, hAty⟩ := haσ.LisType hΔ
    have hallσ := hall'.subst hΔ W
    have hstep : Interp Δ Γ (.appN (.const s ls) (pre ++ [a])) σ ρ
        (indProbe s ls Rs (pre.map (·.subst σ) ++ [a.subst σ]) (rest.map (·.subst σ))) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := indProbe_spec hT hls hlen (xs := []) Rs (Q ++ [R]) (pre.map (·.subst σ) ++ [a.subst σ])
          (rest.map (·.subst σ)) hQ' (by simpa using hr) (by simp [hp]) hΔ
          (by simpa using hallσ)
      refine .app (x := Shape.T (n := (indProbe s ls Rs (pre.map (·.subst σ) ++ [a.subst σ])
        (rest.map (·.subst σ))).1) .bot) h .bot ?_ (.refl hw) ?_
      · refine .entry _ (List.mem_singleton_self _) ?_ (.refl TShape.WF.bot)
        exact .refl hAty haσ
      · refine .of_typed ha ?_
        rw [subst_consList_map]; exact .refl hAty
    replace hstep : Interp Δ Γ (.appN (.const s ls) (pre ++ [a])) σ ρ
        (indProbe s ls Rs ((pre ++ [a]).map (·.subst σ)) (rest.map (·.subst σ))) := by
      rw [List.map_append, List.map_singleton]; exact hstep
    have := indProbe_interp_at hΔ W Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hall'
      hstep
    simpa using this
  | _ :: _, _, _, [], _, hr, _, _, _ => nomatch hr

/-- A type former's application at arguments typed along its telescope has its label-only shape
among its approximants, at any typed stage. -/
theorem indAtom_interp_at {Γ Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} (W : SubstEq Δ σ σ Γ)
    {args : List VExpr} (hargs : args.length = (indArgTys d T ls).length)
    (hall : ArgsEq Γ (indArgTys d T ls) args args) :
    Interp Δ Γ (.appN (.const s ls) args) σ ρ (TShape.indAtom s ls (args.map (·.subst σ))) := by
  have hall' : ArgsEq Γ (indArgTys d T ls) ([] ++ args) ([] ++ args) := by simpa using hall
  have hallσ : ArgsEq Δ (indArgTys d T ls) ([] ++ args.map (·.subst σ))
      ([] ++ args.map (·.subst σ)) := by simpa using hall.subst hΔ W
  have D := indProbe_data hT hls hlen hΔ (args := args.map (·.subst σ)) (by simpa using hargs)
    (by simpa using hallσ)
  have := indProbe_interp_at hT hls hlen hΔ (ρ := ρ) W _ [] [] args rfl hargs rfl hall'
    (D.interp (Γ := Γ) (σ := σ) (ρ := ρ) hT hls hlen (.refl D.wf))
  simpa using this

end


/-! ## The saturated application's family -/

/-- What a saturated type-former application offers: below its inductive shape at a field code
approximating the field telescope at the arguments and inputs. -/
def indOutF (s : Name) (d : VInductDecl) (T : VInductiveType) (ls : List VLevel)
    (Δ p : List VExpr) (xs : List TShape) (m : TShape) : Prop :=
  ∃ fc, Interp Δ (indArgTys d T ls).reverse (indFields T ls) (Subst.dflt.consList p)
      (Valuation.ofList xs) fc ∧ fc.HasType Δ .type ∧ m.LE Δ (TShape.indAtomF s ls p fc)

section
variable {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {ls : List VLevel}
  (hT : IndSpec s d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
include hT hls hlen

theorem IndLabelEq.argsEq {Δ : List VExpr} {as : List VExpr} (h : IndLabelEq Δ s ls as s ls as) :
    ArgsEq Δ (indArgTys d T ls) as as := by
  obtain ⟨-, -, d', t', T', hT', -, -, -, h1, h2, W⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := hT.unique hT'
  exact ⟨by simp [h1], by simp [h2], indArgTys_reverse ▸ W⟩

theorem indOutF_curriedOut : CurriedIOut (indOutF s d T ls) (indArgTys d T ls) where
  bot := ⟨TShape.bot, .bot, .bot (.sort rfl), TShape.bot_le' rfl⟩
  mono hΔ hle := fun ⟨fc, h1, h2, h3⟩ => ⟨fc, h1, h2, hle.trans hΔ h3⟩
  lift hΔ hk hw := fun ⟨fc, h1, h2, h3⟩ => ⟨fc, h1, h2, (TShape.LE.lift_le hΔ hk hw).trans hΔ h3⟩
  join {Δ p xs n x y} hΔ hxs hc _ _ hx hy := by
    obtain ⟨fc₁, I₁, t₁, L₁⟩ := hx
    obtain ⟨fc₂, I₂, t₂, L₂⟩ := hy
    rcases TShape.le_indAtomF hΔ L₁ with hb | ⟨k, ls', as', fc', he, hl, -⟩
    · have : x = .bot := hb; subst this; rw [Shape.bot_join]; exact ⟨fc₂, I₂, t₂, L₂⟩
    have Wp : SubstEq Δ (Subst.dflt.consList p) (Subst.dflt.consList p)
        (indArgTys d T ls).reverse := (IndLabelEq.argsEq hT hls hlen (hl.symm hΔ).refl_l).2.2
    obtain ⟨u, hF⟩ := hT.fields_typed hls (ls := ls)
    obtain ⟨hcf, hj⟩ := (hF.dir (hT.argTele hls)).1.join hΔ Wp (Valuation.ofList_wf hxs) I₁ I₂
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ I₁.wf I₂.wf hcf
    have hlp : IndLabelEq Δ s ls p s ls p := (hl.symm hΔ).refl_l
    refine ⟨_, hj, t₁.join_sort' hΔ rfl t₂ hcf, ?_⟩
    rw [← TShape.join_T]
    exact TShape.join_le hΔ (L₁.trans hΔ (TShape.indAtomF_le hΔ hlp hl₁))
      (L₂.trans hΔ (TShape.indAtomF_le hΔ hlp hl₂))
  subst {Δ Θ τ p xs m} hΘ W := fun ⟨fc, h1, h2, h3⟩ => by
    refine ⟨fc.subst τ, ?_, h2.subst hΘ W, ?_⟩
    · have := h1.subst hΘ W
      rwa [VExpr.Subst.consList_comp, VExpr.Subst.dflt_comp, ← Valuation.ofList_map] at this
    · have := h3.subst hΘ W
      rwa [TShape.indAtomF_subst] at this
  congr {Δ p p' xs m} hΔ hp := fun ⟨fc, h1, h2, h3⟩ => by
    obtain ⟨u, hF⟩ := hT.fields_typed hls (ls := ls)
    exact ⟨fc, h1.stage hΔ (hT.argTele hls) hF hp.2.2, h2,
      h3.trans hΔ (TShape.indAtomF_le hΔ (hT.argsEq hls hlen hp) (.refl h2.wf.1))⟩
  inp {Δ p xs xs' m} hΔ hx := fun ⟨fc, h1, h2, h3⟩ =>
    ⟨fc, h1.mono_val hΔ fun {i _} _ => Valuation.ofList_le hx i, h2, h3⟩

theorem indOutF_compat : CurriedICompat (indOutF s d T ls) (indArgTys d T ls) := by
  intro Δ p p' xs xs' n x y hΔ hp hxs hwx hwy hx hy
  obtain ⟨fc₁, I₁, t₁, L₁⟩ := hx
  obtain ⟨fc₂, I₂, t₂, L₂⟩ := hy
  obtain ⟨u, hF⟩ := hT.fields_typed hls (ls := ls)
  have hTs := hT.argTele hls
  obtain ⟨hle₁, hle₂, hwJ⟩ := zipJoin_bounds hΔ hxs hwx hwy
  have I₂' := I₂.stage hΔ hTs hF (hp.2.2.symm hΔ)
  obtain ⟨hc, -⟩ := (hF.dir hTs).1.join hΔ hp.2.2.left (Valuation.ofList_wf hwJ)
    (I₁.mono_val hΔ fun {i _} _ => Valuation.ofList_le hle₁ i)
    (I₂'.mono_val hΔ fun {i _} _ => Valuation.ofList_le hle₂ i)
  have hA := TShape.indAtomF_compat (hT.argsEq hls hlen hp) hc
  exact TShape.Compat.T.1 ((((hA.anti_right hΔ L₂).symm hΔ).anti_right hΔ L₁).symm hΔ)

/-- A type-former shape's full paths end in the saturated family. -/
theorem IndData.curriedF {Δ : List VExpr} {cs : TShape} {dom fcs : List Nat → TShape}
    (D : IndData Δ s d T ls cs dom fcs) : CurriedI (indOutF s d T ls) Δ [] [] (indArgTys d T ls) cs :=
  CurriedI.of_paths D.curried fun path es hf hl => by
    obtain ⟨h1, h2⟩ := D.leaf path es hf hl
    exact ⟨fcs path, by simpa [pathStage, pathVal] using D.fcI path es hf hl, h1,
      by simpa using h2⟩

end

end Lean4Lean.Labelled
