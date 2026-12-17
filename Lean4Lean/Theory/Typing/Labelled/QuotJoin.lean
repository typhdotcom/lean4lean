import Lean4Lean.Theory.Typing.Labelled.RecEta

/-! # Joins of the quotient's curried shapes

`Quot.mk`'s shapes join as a constructor's do (`mkConst_join`). `Quot.lift`'s clause premises are
collected as `LiftData`, which survives substitution and joins as the recursor's `RecData` does.
Two witnesses at related arguments and compatible inputs give related leaf stages and compatible
leaf inputs (`LiftWitness.pair`): the major premises' `qmk` inputs are compatible, so their element
labels are related; at a proposition the elements are proofs. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## The telescopes -/

theorem length_liftArgTys {ls : List VLevel} : (liftArgTys ls).length = 6 := rfl
theorem length_mkArgTys {ls : List VLevel} : (mkArgTys ls).length = 3 := rfl

theorem quotCtx_eq {ls : List VLevel} :
    quotCtx ls = (liftArgTys ls).take 5 ++ [.bvar 4] := by
  simp [quotCtx, quotCtx0, liftArgTys, List.map_take, VExpr.instL]

theorem QuotSpec.liftArgTele (hq : QuotSpec) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) :
    ⊢ (liftArgTys ls).reverse := by
  rw [← List.map_reverse]; exact hq.liftTele.instL hls

theorem lift_take5_tele {ls : List VLevel} (h : ⊢ (liftArgTys ls).reverse) :
    ⊢ ((liftArgTys ls).take 5).reverse := by
  have e : liftArgTys ls = (liftArgTys ls).take 5 ++ (liftArgTys ls).drop 5 :=
    (List.take_append_drop ..).symm
  rw [e, List.reverse_append] at h
  exact onCtx_append_right h

/-- `α` is a type in the first five binders. -/
theorem alpha_typed {ls : List VLevel} {u : VLevel} (hls : ls = [u, v])
    (h : ⊢ ((liftArgTys ls).take 5).reverse) :
    ((liftArgTys ls).take 5).reverse ⊢ .bvar 4 : .sort u := by
  subst hls
  exact .bvar (by
    show Lookup [_, _, _, _, _] 4 _
    exact .succ (.succ (.succ (.succ .zero))))

theorem QuotSpec.quotCtxTele (hq : QuotSpec) {ls : List VLevel} {u v : VLevel}
    (hls : ls = [u, v]) (hl : ∀ l ∈ ls, l.WF LModel.U) : ⊢ (quotCtx ls).reverse := by
  have h5 := lift_take5_tele (hq.liftArgTele hl)
  rw [quotCtx_eq, List.reverse_append]
  exact ⟨h5, _, alpha_typed hls h5⟩

theorem lookup_zero' {Γ : List VExpr} {A ty : VExpr} (e : A.lift = ty) : Lookup (A :: Γ) 0 ty :=
  e ▸ .zero

theorem lookup_succ' {Γ : List VExpr} {n : Nat} {A ty ty' : VExpr} (h : Lookup Γ n ty)
    (e : ty.lift = ty') : Lookup (A :: Γ) (n+1) ty' := e ▸ .succ h

/-- The rule's right side `f a` is typed at `β` under the rule's binders. -/
theorem QuotSpec.body_typed (_hq : QuotSpec) {ls : List VLevel} {u v : VLevel}
    (hls : ls = [u, v]) (hl : ∀ l ∈ ls, l.WF LModel.U) :
    (quotCtx ls).reverse ⊢ .app (.bvar 2) (.bvar 0) : .bvar 3 := by
  subst hls
  have l2 : Lookup (quotCtx [u, v]).reverse 2 (.forallE (.bvar 5) (.bvar 4)) :=
    lookup_succ' (lookup_succ' (lookup_zero' rfl) rfl) rfl
  have l0 : Lookup (quotCtx [u, v]).reverse 0 (.bvar 5) := lookup_zero' rfl
  exact VEnv.IsDefEq.appDF (B := .bvar 4) (.bvar l2) (.bvar l0)

/-! ## `Quot.mk` -/

/-- **Two curried `Quot.mk` shapes join.** -/
theorem mkConst_join {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u : VLevel} {σ ρ}
    (hq : QuotSpec) (hls : ls = [u]) (hu : u.WF LModel.U)
    {cs₁ cs₂ : TShape} {dom₁ dom₂ : List Nat → TShape}
    (hcs₁ : CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) cs₁) (hw₁ : cs₁.WF Δ)
    (hd₁ : ∀ path pre e, cs₁.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom₁ path))
    (hs₁ : ∀ path pre e, cs₁.follow path = some (pre ++ [e]) →
      (dom₁ path).HasType Δ .type ∧
      (dom₁ path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hcs₂ : CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) cs₂) (hw₂ : cs₂.WF Δ)
    (hd₂ : ∀ path pre e, cs₂.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom₂ path))
    (hs₂ : ∀ path pre e, cs₂.follow path = some (pre ++ [e]) →
      (dom₂ path).HasType Δ .type ∧
      (dom₂ path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp) :
    cs₁.Compat Δ cs₂ ∧ (cs₁.join cs₂).WF Δ ∧ Interp Δ Γ (.const ``Quot.mk ls) σ ρ (cs₁.join cs₂) ∧
      cs₁.LE Δ (cs₁.join cs₂) ∧ cs₂.LE Δ (cs₁.join cs₂) := by
  have O := hq.mkCurriedOut hls hu (Univ.mk u).rel
  have hTs : ⊢ (mkArgTys ls).reverse := hq.mkArgTele hls hu
  have hcc := CurriedI.compat O (hq.mkCurriedOut_compat hls hu _) hTs (Q := []) rfl hΔ ArgsEq.nil
    .nil (by simp) (by simp) hw₁ hw₂ hcs₁ hcs₂
  have hwj := hw₁.join hΔ hcc hw₂
  have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hw₁ hw₂ hcc
  refine ⟨hcc, hwj, ?_, hl₁, hl₂⟩
  have key {dom : List Nat → TShape} {cs : TShape} (hK : cs.1 ≤ max cs₁.1 cs₂.1) (hw : cs.WF Δ)
      (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
        Interp Δ (teleCtx (mkArgTys ls) pre.length)
          (teleEntry (mkArgTys ls) pre.length) (pathStage pre) (pathVal pre) (dom path))
      (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
        (dom path).HasType Δ .type ∧
        (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
          e.tm e.inp)
      {path pre e} (hf : (cs.lift (max cs₁.1 cs₂.1)).follow path = some (pre ++ [e])) :
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path) ∧
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp := by
    obtain ⟨es, hes, hrel⟩ := TShape.follow_lift hK hf
    obtain ⟨pre₀, e₀, rfl, hpre, ⟨j, hj, -, rfl⟩⟩ := Forall₂.append_single_inv hrel
    have hwes := TShape.follow_wf hw hes
    have hlen' : pre₀.length = pre.length := Lean4Lean.List.Forall₂.length_eq hpre
    have hstage : pathStage pre = pathStage pre₀ := by simp only [pathStage, map_tm_of_lift hpre]
    have hinp := lift_inputs_le hΔ hpre fun e he => (hwes e (List.mem_append_left _ he)).1
    have hI := hd path pre₀ e₀ hes
    obtain ⟨hty, hsl⟩ := hs path pre₀ e₀ hes
    rw [hlen'] at hI hsl
    refine ⟨?_, hty, hsl.1.lift_subject hΔ hj, ?_⟩
    · rw [hstage]
      exact hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hinp i
    · rw [hstage]; exact hsl.2
  refine .mkConst (dom := mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length dom₁ dom₂)
    hq hls hu (CurriedI.join O hΔ (by simp) hcc hw₁ hw₂ hcs₁ hcs₂) hwj
    (fun path pre e hf => ?_) (fun path pre e hf => ?_) (.refl hwj)
  all_goals
    cases path with
    | nil => exact absurd hf (by simp [TShape.follow])
    | cons i is =>
      rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
      · simp only [mergeW, hi', ite_true]
        have := key (Nat.le_max_left ..) hw₁ hd₁ hs₁ hf'
        first | exact this.1 | exact this.2
      · simp only [mergeW, Nat.not_lt.2 hi', ite_false]
        have := key (Nat.le_max_right ..) hw₂ hd₂ hs₂ hf'
        first | exact this.1 | exact this.2

/-! ## `Quot.lift` -/

/-- The premises of `Interp.liftConst`, bundled. -/
structure LiftData (Δ : List VExpr) (ls : List VLevel) (u : VLevel) (cs : TShape)
    (dom dcod : List Nat → TShape) (wa : List Nat → VExpr) : Prop where
  curried : CurriedI (fun _ _ _ _ => True) Δ [] [] (liftArgTys ls) cs
  wf : cs.WF Δ
  domI : ∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (liftArgTys ls).length →
    Interp Δ (teleCtx (liftArgTys ls) pre.length) (teleEntry (liftArgTys ls) pre.length)
      (pathStage pre) (pathVal pre) (dom path)
  domSlot : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
    pre.length < (liftArgTys ls).length →
    (dom path).HasType Δ .type ∧
    (dom path).Slot Δ ((teleEntry (liftArgTys ls) pre.length).subst (pathStage pre)) e.tm e.inp
  wit : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
    LiftWitness Δ u (es.map (·.tm)) (es.map (·.inp)) (wa path)
  leaf : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
    Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
      (liftStage (es.map (·.tm)) (wa path)) (Valuation.ofList (liftList (es.map (·.inp))))
      (leafOut es)
  codI : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
    Interp Δ (liftArgTys ls).reverse (.bvar 3) (pathStage es) (pathVal es) (dcod path)
  codSlot : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
    (dcod path).HasType Δ .type ∧
    (dcod path).Slot Δ ((VExpr.bvar 3).subst (pathStage es))
      (VExpr.appN (.const ``Quot.lift ls) (es.map (·.tm))) (leafOut es)

theorem LiftData.interp {Δ Γ : List VExpr} {ls : List VLevel} {u v : VLevel} {σ ρ m}
    {cs : TShape} {dom dcod : List Nat → TShape} {wa} (hq : QuotSpec) (hls : ls = [u, v])
    (hu : u.WF LModel.U) (hv : v.WF LModel.U) (D : LiftData Δ ls u cs dom dcod wa)
    (hle : m.LE Δ cs) : Interp Δ Γ (.const ``Quot.lift ls) σ ρ m :=
  .liftConst hq hls hu hv D.curried D.wf D.domI D.domSlot D.wit D.leaf D.codI D.codSlot hle

theorem LiftData.subst {Δ Θ : List VExpr} (hΘ : ⊢ Θ) {τ : Subst} (W : SubstEq Θ τ τ Δ)
    {ls : List VLevel} {u : VLevel} {cs : TShape} {dom dcod : List Nat → TShape} {wa}
    (D : LiftData Δ ls u cs dom dcod wa) :
    LiftData Θ ls u (cs.subst τ) (fun path => (dom path).subst τ)
      (fun path => (dcod path).subst τ) (fun path => (wa path).subst τ) := by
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
    rw [← liftStage_map, ← Valuation.ofList_map, ← liftList_map, ← leafOut_map] at this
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

theorem Interp.liftConst_data {Δ Γ : List VExpr} {ls : List VLevel} {σ ρ m} (hq : QuotSpec)
    (H : Interp Δ Γ (.const ``Quot.lift ls) σ ρ m) :
    m.2 = .bot ∨ ∃ u v cs dom dcod wa, ls = [u, v] ∧ u.WF LModel.U ∧ v.WF LModel.U ∧
      LiftData Δ ls u cs dom dcod wa ∧ m.LE Δ cs := by
  generalize hn : ``Quot.lift = n at H
  cases H with
  | bot => exact .inl rfl
  | const hδ => subst hn; exact (hq.not_δ quotLift_mem hδ).elim
  | indConst hT => subst hn; exact (hq.not_ind quotLift_mem hT).elim
  | ctorConst hc => subst hn; exact (hq.not_ctor quotLift_mem hc).elim
  | recConst hr => subst hn; exact (hq.not_recG quotLift_mem hr).elim
  | quotConst => exact absurd hn (by decide)
  | mkConst => exact absurd hn (by decide)
  | liftConst _ h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .inr ⟨_, _, _, _, _, _, h2, h3, h4, ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩

/-! ### Lifting a path's inputs -/

theorem qmkVal_le_lift {Δ : List VExpr} (hΔ : ⊢ Δ) {x : TShape} (hw : x.WF Δ) {j : Nat}
    (hj : x.1 ≤ j) : (qmkVal x).LE Δ (qmkVal (x.lift j)) := by
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => exact TShape.bot_le' rfl
  | succ n =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
    cases s with
    | qmk ls as y =>
      exact TShape.self_le_lift hΔ (Nat.le_of_succ_le_succ hj) hw.2
    | _ => exact TShape.bot_le' rfl

theorem inputs_lift_rel : ∀ {es₀ es : List (Entry TShape)}, List.Forall₂ LiftRel es₀ es →
    List.Forall₂ (fun x x' : TShape => ∃ j, x.1 ≤ j ∧ x' = x.lift j)
      (es₀.map (·.inp)) (es.map (·.inp))
  | _, _, .nil => .nil
  | _, _, .cons ⟨j, hj, _, rfl⟩ t => .cons ⟨j, hj, rfl⟩ (inputs_lift_rel t)

theorem getElem?_rel {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {i : Nat} {x : α}, l[i]? = some x →
      ∃ y, l'[i]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h _, 0, _, e => by cases e; exact ⟨_, rfl, h⟩
  | _, _, .cons _ t, i+1, _, e => getElem?_rel t (by simpa using e)

theorem liftList_lift_le {Δ : List VExpr} (hΔ : ⊢ Δ) {es₀ es : List (Entry TShape)}
    (hr : List.Forall₂ LiftRel es₀ es) (hw : ∀ e ∈ es₀, e.inp.WF Δ) :
    List.Forall₂ (TShape.LE Δ) (liftList (es₀.map (·.inp))) (liftList (es.map (·.inp))) := by
  refine Forall₂.append' (Forall₂.take' 5 (lift_inputs_le hΔ hr hw)) (.cons ?_ .nil)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h5 : (es₀.map (·.inp))[5]? with
  | none =>
    have : (es.map (·.inp))[5]? = none := by
      rw [List.getElem?_eq_none_iff] at h5 ⊢
      rw [← Lean4Lean.List.Forall₂.length_eq (inputs_lift_rel hr)]; exact h5
    rw [this]; exact TShape.bot_le' rfl
  | some x =>
    obtain ⟨y, hy, j, hj, rfl⟩ := getElem?_rel (inputs_lift_rel hr) h5
    rw [hy]
    have hx : x.WF Δ := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h5); exact hw e he
    exact qmkVal_le_lift hΔ hx hj

theorem LiftWitness.lift {Δ : List VExpr} {u ts a} {es₀ es : List (Entry TShape)}
    (hr : List.Forall₂ LiftRel es₀ es) (h : LiftWitness Δ u ts (es₀.map (·.inp)) a) :
    LiftWitness Δ u ts (es.map (·.inp)) a := by
  rcases h with ⟨hrel, k, ls', as, y, hx, hl⟩ | hP
  · obtain ⟨_, hy, j, hj, rfl⟩ := getElem?_rel (inputs_lift_rel hr) hx
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
    exact .inl ⟨hrel, j, ls', as, y.lift j, hy, hl⟩
  · exact .inr hP

section
variable {Δ : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u : VLevel} {cs : TShape}
  {dom dcod : List Nat → TShape} {wa : List Nat → VExpr}
  (D : LiftData Δ ls u cs dom dcod wa) {K : Nat} (hK : cs.1 ≤ K)
include hΔ D hK

theorem LiftData.lift_dom {path pre e} (hf : (cs.lift K).follow path = some (pre ++ [e]))
    (hl : pre.length < (liftArgTys ls).length) :
    Interp Δ (teleCtx (liftArgTys ls) pre.length)
      (teleEntry (liftArgTys ls) pre.length) (pathStage pre) (pathVal pre) (dom path) ∧
    (dom path).HasType Δ .type ∧
    (dom path).Slot Δ ((teleEntry (liftArgTys ls) pre.length).subst (pathStage pre))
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

theorem LiftData.lift_full {path es} (hf : (cs.lift K).follow path = some es)
    (hl : es.length = (liftArgTys ls).length) :
    LiftWitness Δ u (es.map (·.tm)) (es.map (·.inp)) (wa path) ∧
    Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
      (liftStage (es.map (·.tm)) (wa path)) (Valuation.ofList (liftList (es.map (·.inp))))
      (leafOut es) ∧
    Interp Δ (liftArgTys ls).reverse (.bvar 3) (pathStage es) (pathVal es) (dcod path) ∧
    (dcod path).HasType Δ .type ∧
    (dcod path).Slot Δ ((VExpr.bvar 3).subst (pathStage es))
      (VExpr.appN (.const ``Quot.lift ls) (es.map (·.tm))) (leafOut es) := by
  obtain ⟨es₀, hes, hrel⟩ := TShape.follow_lift hK hf
  have hwes := TShape.follow_wf D.wf hes
  have hl₀ : es₀.length = (liftArgTys ls).length :=
    (Lean4Lean.List.Forall₂.length_eq hrel).trans hl
  have htm := map_tm_of_lift hrel
  have hne : es₀ ≠ [] := by rintro rfl; rw [length_liftArgTys] at hl₀; cases hl₀
  obtain ⟨jj, -, hjo, hlast⟩ := LiftRel.getLast hrel hne
  have hleaf : leafOut es = (leafOut es₀).lift jj := by simp only [leafOut, hlast]
  have hW := D.wit path es₀ hes hl₀
  have hinp := lift_inputs_le hΔ hrel fun e he => (hwes e he).1
  have hpv : (pathVal es₀).LE Δ (liftArgTys ls).reverse (pathVal es) :=
    fun {i _} _ => Valuation.ofList_le hinp i
  have hps : pathStage es = pathStage es₀ := by simp only [pathStage, htm]
  obtain ⟨hty, hsl⟩ := D.codSlot path es₀ hes hl₀
  refine ⟨htm ▸ hW.lift hrel, ?_, ?_, hty, ?_⟩
  · rw [htm, hleaf]
    exact Interp.lift hΔ hjo ((D.leaf path es₀ hes hl₀).mono_val hΔ
      fun {i _} _ => Valuation.ofList_le (liftList_lift_le hΔ hrel fun e he => (hwes e he).1) i)
  · rw [hps]; exact (D.codI path es₀ hes hl₀).mono_val hΔ hpv
  · rw [hps, htm, hleaf]; exact ⟨hsl.1.lift_subject hΔ hjo, hsl.2⟩

end

theorem LiftData.join {Δ : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u : VLevel}
    {cs₁ cs₂ : TShape} {dom₁ dcod₁ dom₂ dcod₂ : List Nat → TShape} {wa₁ wa₂ : List Nat → VExpr}
    (D₁ : LiftData Δ ls u cs₁ dom₁ dcod₁ wa₁) (D₂ : LiftData Δ ls u cs₂ dom₂ dcod₂ wa₂)
    (hcc : cs₁.Compat Δ cs₂) :
    LiftData Δ ls u (cs₁.join cs₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length dom₁ dom₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length dcod₁ dcod₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length wa₁ wa₂) := by
  have hne : (liftArgTys ls).length ≠ 0 := by rw [length_liftArgTys]; decide
  refine ⟨CurriedI.join (CurriedIOut.true (Ts := liftArgTys ls)) hΔ (by simp) hcc D₁.wf D₂.wf
      D₁.curried D₂.curried,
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

end Lean4Lean.Labelled

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ### Two witnesses -/

theorem TShape.Compat.qmk_inv {Δ : List VExpr} {k k' : Nat} {ls ls' : List VLevel}
    {as as' : List VExpr} {y : Shape k} {y' : Shape k'}
    (h : TShape.Compat Δ (Shape.T (n := k+1) (.qmk ls as y)) (Shape.T (n := k'+1) (.qmk ls' as' y'))) :
    MkLabelEq Δ ls as ls' as' ∧ TShape.Compat Δ y.T y'.T := by
  have h' := (TShape.Compat.def (k := max k k' + 1)
    (Nat.succ_le_succ (Nat.le_max_left ..)) (Nat.succ_le_succ (Nat.le_max_right ..))).1 h
  obtain ⟨hl, hf⟩ := h'
  exact ⟨hl, (TShape.Compat.def (k := max k k') (Nat.le_max_left ..) (Nat.le_max_right ..)).2 hf⟩

theorem qmkVal_compat {Θ : List VExpr} {x y : TShape} (h : x.Compat Θ y) :
    (qmkVal x).Compat Θ (qmkVal y) := by
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => exact TShape.Compat.bot_left (n := 0)
  | succ n =>
    cases s with
    | qmk ls as z =>
      obtain ⟨n', s'⟩ := y
      cases n' with
      | zero => exact TShape.Compat.bot_right (n := 0)
      | succ n' =>
        cases s' with
        | qmk ls' as' z' => exact (TShape.Compat.qmk_inv h).2
        | _ => exact TShape.Compat.bot_right (n := 0)
    | _ => exact TShape.Compat.bot_left (n := 0)

theorem list_six {α : Type _} : ∀ {l : List α}, l.length = 6 → ∃ a b c d e f, l = [a, b, c, d, e, f]
  | [a, b, c, d, e, f], _ => ⟨a, b, c, d, e, f, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h => by
    simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

theorem liftStage_eq {t0 t1 t2 t3 t4 t5 a : VExpr} :
    liftStage [t0, t1, t2, t3, t4, t5] a = (Subst.dflt.consList [t0, t1, t2, t3, t4]).cons a := by
  show Subst.dflt.consList ([t0, t1, t2, t3, t4] ++ [a]) = _
  exact Subst.consList_concat ..

theorem bvar4_consList {t0 t1 t2 t3 t4 : VExpr} :
    (VExpr.bvar 4).subst (Subst.dflt.consList [t0, t1, t2, t3, t4]) = t0 := rfl

/-- **Two witnesses at related arguments and compatible inputs** have related leaf stages and
compatible leaf inputs. -/
theorem LiftWitness.pair (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts₁ ts₂ : List VExpr} {xs₁ xs₂ : List TShape} {a₁ a₂ : VExpr}
    (hargs : ArgsEq Θ (liftArgTys ls) ts₁ ts₂)
    (hinps : List.Forall₂ (TShape.Compat Θ) xs₁ xs₂)
    (W₁ : LiftWitness Θ u ts₁ xs₁ a₁) (W₂ : LiftWitness Θ u ts₂ xs₂ a₂) :
    SubstEq Θ (liftStage ts₁ a₁) (liftStage ts₂ a₂) (quotCtx ls).reverse ∧
      List.Forall₂ (TShape.Compat Θ) (liftList xs₁) (liftList xs₂) := by
  have hV : List.Forall₂ (TShape.Compat Θ) (liftList xs₁) (liftList xs₂) := by
    refine Forall₂.append' (Forall₂.take' _ hinps) (.cons (qmkVal_compat ?_) .nil)
    exact Forall₂.getD' (TShape.Compat.bot_left (n := 0)) hinps 5
  refine ⟨?_, hV⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := list_six (hargs.1.trans length_liftArgTys)
  obtain ⟨t0', t1', t2', t3', t4', t5', rfl⟩ := list_six (hargs.2.1.trans length_liftArgTys)
  have h5 : ArgsEq Θ ((liftArgTys ls).take 5) [t0, t1, t2, t3, t4] [t0', t1', t2', t3', t4'] := by
    have e : liftArgTys ls = (liftArgTys ls).take 5 ++ (liftArgTys ls).drop 5 :=
      (List.take_append_drop ..).symm
    have := (e ▸ hargs).takeLen
    simpa [liftTy0, quotTy0] using this
  have hte := lift_take5_tele (hq.liftArgTele hl)
  have hα : Θ ⊢ t0 ≡ t0' : .sort u := by
    have l5 : Lookup (liftArgTys ls).reverse 5 (.sort u) := by
      subst hls
      exact lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ' (lookup_succ'
        (lookup_zero' rfl) rfl) rfl) rfl) rfl) rfl
    exact hargs.2.2.lookup l5
  have hhead : Θ ⊢ a₁ ≡ a₂ : t0 := by
    rcases W₁ with ⟨hr₁, k₁, ls₁, as₁, y₁, hx₁, hl₁⟩ | ⟨hr₁, A₁, hA₁, ha₁⟩ <;>
      rcases W₂ with ⟨hr₂, k₂, ls₂, as₂, y₂, hx₂, hl₂⟩ | ⟨hr₂, A₂, hA₂, ha₂⟩
    · obtain ⟨z, hz, hc⟩ := getElem?_rel hinps hx₁
      rw [hx₂] at hz; cases hz
      have hm := ((hl₁.symm hΘ).trans hΘ (TShape.Compat.qmk_inv hc).1).trans hΘ hl₂
      obtain ⟨-, -, -, -, -, -, -, W⟩ := hm
      cases W with | cons _ _ hh => exact hh
    · rw [hr₁] at hr₂; cases hr₂
    · rw [hr₁] at hr₂; cases hr₂
    · cases hA₁; cases hA₂
      have hu0 : u ≈ .zero := VLevel.isZero_iff.1 (by simpa using hr₁)
      have hu : u.WF LModel.U := hl u (by simp [hls])
      have hs : Θ ⊢ VExpr.sort u ≡ .sort .zero : .sort (.succ u) := .sortDF hu trivial hu0
      have hp : Θ ⊢ t0 : .sort .zero := hs.defeqDF hα.hasType.1
      exact .proofIrrel hp ha₁ (hα.symm.defeqDF ha₂)
  rw [liftStage_eq, liftStage_eq, quotCtx_eq, List.reverse_append]
  exact .cons h5.2.2 (alpha_typed hls hte) hhead

theorem LiftWitness.stage_substEq (hq : QuotSpec) {ls : List VLevel} {u v : VLevel}
    (hls : ls = [u, v]) (hl : ∀ l ∈ ls, l.WF LModel.U) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts : List VExpr} {xs : List TShape} {a : VExpr} (hargs : ArgsEq Θ (liftArgTys ls) ts ts)
    (hw : ∀ x ∈ xs, x.WF Θ) (W : LiftWitness Θ u ts xs a) :
    SubstEq Θ (liftStage ts a) (liftStage ts a) (quotCtx ls).reverse :=
  (W.pair hq hls hl hΘ hargs (Forall₂.of_refl fun x hx =>
    TShape.Compat.of_common_upper hΘ (hw x hx) (.refl (hw x hx)) (.refl (hw x hx))) W).1

end Lean4Lean.Labelled
