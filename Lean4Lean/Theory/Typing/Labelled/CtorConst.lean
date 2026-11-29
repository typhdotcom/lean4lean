import Lean4Lean.Theory.Typing.Labelled.Relevel

/-! # The constructor's interpretation, at its type

A curried constructor shape (`Interp.ctorConst`) is hereditarily typed at a Π-code read along its
telescope (`curriedCode`): at each node the domain code is the join of the node's per-entry
witnesses, an approximant of the argument's type, and at the end each leaf's code is the
approximant of the constructor's result the clause carries for it. This is the semantic typing the
`constDF` rule asks of a constructor, at the telescope form of its type (`ctorPi`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

section
variable {cn : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {c : VConstructor}
  {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
  (hlen : ls.length = d.uvars)
include hc hls hlen

/-- The type former's arguments at the constructor's result, at the constructor's arguments, begin
with its parameters. -/
theorem ctorResArgs_take {args : List VExpr}
    (hl : args.length = d.params.length + c.fields.length) :
    ((ctorResArgs d c ls).map (·.subst (Subst.dflt.consList args))).take d.params.length =
      args.take d.params.length := by
  obtain ⟨ps, fl, rfl, hp, hf⟩ : ∃ ps fl, args = ps ++ fl ∧ ps.length = d.params.length ∧
      fl.length = c.fields.length :=
    ⟨_, _, (List.take_append_drop d.params.length args).symm, by simp; omega, by simp; omega⟩
  rw [List.take_left' hp, ctorResArgs, List.map_append,
    List.take_append_of_le_length (by simp [VExpr.bvars]),
    List.take_of_length_le (by simp [VExpr.bvars]), Subst.consList_append,
    show c.fields.length = 0 + fl.length by omega, VExpr.subst_bvars_consList_ge, ← hp,
    VExpr.subst_bvars_consList]

/-- **A constructor application with uninformative fields is typed at the type former's atom**:
its fields have nothing to be typed at. -/
theorem ctorLeaf_bot {Δ : List VExpr} (hΔ : ⊢ Δ) {args : List VExpr}
    (hargs : ArgsEq Δ (ctorArgTys d c ls) args args) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {K : Nat} {fv : List (Shape K)} (hfv : T.ctors = [c] → ∀ y ∈ fv, y = .bot)
    (hw : Shape.WF (n := K+1) Δ (.ctor cn ls (args.take d.params.length)
      (args.drop d.params.length) fv)) :
    ∃ D, (∀ xs, Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (Subst.dflt.consList args) (Valuation.ofList xs) D) ∧ D.HasType Δ .type ∧
      D.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
        (Subst.dflt.consList args)) (.appN (.const cn ls) args)
        (Shape.T (n := K+1) (.ctor cn ls (args.take d.params.length)
          (args.drop d.params.length) fv)) := by
  have hT := hc.1.ind
  have hres := hc.1.res hls hlen
  have hlenr : (ctorResArgs d c ls).length = (indArgTys d T ls).length := by
    simp [ctorResArgs, hc.1.indLen]
  have hall : ArgsEq (ctorArgTys d c ls).reverse (indArgTys d T ls) (ctorResArgs d c ls)
      (ctorResArgs d c ls) := ⟨hlenr, hlenr, by rw [indArgTys_reverse]; exact hres⟩
  have hI (xs : List TShape) := indAtom_interp_at hT hls hlen hΔ (σ := Subst.dflt.consList args)
    (ρ := Valuation.ofList xs) hargs.2.2 hlenr hall
  have hl := hT.argsEq hls hlen (hall.subst hΔ hargs.2.2)
  have hwa := TShape.WF.indAtom hl
  have hta : (TShape.indAtom T.name ls ((ctorResArgs d c ls).map (·.subst
      (Subst.dflt.consList args)))).HasType Δ .type :=
    .ind hwa (fun _ _ _ => Bool.le_true _) (.bot (.sort rfl))
  refine ⟨_, hI, hta, ?_, ⟨hwa.1, ⟨ls, _, hl, .inl (by simp [VExpr.subst_appN, VExpr.subst])⟩,
    trivial⟩⟩
  have hty : TShape.HasType Δ (Shape.T (n := K+1) (.ctor cn ls (args.take d.params.length)
      (args.drop d.params.length) fv)) (TShape.indAtom T.name ls ((ctorResArgs d c ls).map
        (·.subst (Subst.dflt.consList args)))) := by
    refine .ctor hw hwa (.bot (.sort rfl)) hc rfl (fun _ _ => ⟨forall₂_equiv_refl ls, ?_⟩) hrel
    have hargl : args.length = d.params.length + c.fields.length := by simpa using hargs.1
    rw [ctorResArgs_take hc hls hlen hargl]
    exact CtorLabelEq.params (hc.argsEq hls hlen hargs) hc
  refine .ind (qs := fv.map fun _ => TShape.bot) hty hw (by simp [TShape.fields]) ?_ ?_
    (fun t ht => ?_)
  rotate_left 2
  · cases ht
    have := TShape.ProjNamed.of_label (fv := fv) (k := K) (hc.argsEq hls hlen hargs)
    rwa [List.take_append_drop] at this
  · intro cn' ls' ps' d' t' T' c' he hcs' h1 i y q l hy hq hl'
    simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcs'
    simp only [TShape.fields, List.getElem?_map, Option.map_eq_some_iff] at hy hq
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨_, -, rfl⟩ := hq
    refine ⟨TShape.Reach.of_bot_chain _ _ _ ?_, fun hb => absurd ?_ hb⟩
    · have := hw.2.1
      simp only [TShape.fieldLabels, TShape.fields, List.length_take, List.length_map]
      simp only [List.length_drop] at this ⊢; omega
    · show y₀ = _; exact hfv h1 y₀ (List.mem_of_getElem? hy₀)
  · intro cn' ls' ps' d' t' T' c' he hcs' h1 i y q l hy hq hl'
    simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcs'
    simp only [TShape.fields, List.getElem?_map, Option.map_eq_some_iff] at hy hq
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨_, -, rfl⟩ := hq
    rw [hfv h1 y₀ (List.mem_of_getElem? hy₀)]
    exact TShape.Named.bot (.bot (.bot (.sort rfl)))

theorem ctorPi_typed : ∃ u, [] ⊢ ctorPi d T c ls : .sort u := by
  obtain ⟨_, hres⟩ := hc.1.resTy hls hlen
  exact foralls_typed (ctorArgTys d c ls) (Γ := []) (by simpa [ctorTele] using hc.tele' hls)
    (by simpa [ctorTele] using hres)

/-- **A curried constructor shape is hereditarily typed at an approximant of its telescope**, and
names the constant: `curriedCode`, with each full path's leaf typed at its own code (`dcod`). -/
theorem ctorConst_named {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape} {dom dcod : List Nat → TShape}
    (hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs) (hw : cs.WF Δ)
    (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hdc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) (dcod path))
    (hsc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es)) {σ₀ ρ₀} :
    ∃ a, Interp Δ [] (ctorPi d T c ls) σ₀ ρ₀ a ∧ a.HasType Δ .type ∧ a.WF Δ (ctorPi d T c ls) ∧
      a.Named Δ cs (VExpr.const cn ls) := by
  obtain ⟨_, hres⟩ := hc.1.resTy hls hlen
  obtain ⟨a, haI, hat, haw, han, -⟩ := curriedCode (Ts := ctorArgTys d c ls)
    (hed := some (.const cn ls)) (hc.tele' hls) (by simpa [ctorTele] using hres) hΔ _ [] rfl
    (p := []) (xs := []) (dom := dom) ArgsEq.nil (by simp) hw hcs
    (fun path pre e hf _ => by simpa using hd path pre e hf)
    (fun path pre e hf _ => by simpa using hs path pre e hf)
    (fun path es hf hl => by
      obtain ⟨hty, hsl⟩ := hsc path es hf hl
      exact ⟨dcod path, by simpa using hdc path es hf hl, hty, by simpa using hsl.2,
        by simpa using hsl.1⟩)
  obtain ⟨_, hpi⟩ := ctorPi_typed hc hls hlen
  have hcl : (ctorPi d T c ls).ClosedN := VEnv.IsDefEq.closedN henv hpi trivial
  refine ⟨a, (haI.nil_stage hΔ hpi : Interp Δ [] _ σ₀ ρ₀ a), hat, ?_, han⟩
  have := haw
  change TShape.WF Δ a ((ctorPi d T c ls).subst Subst.dflt) at this
  rwa [hcl.subst_eq Subst.Fixes.zero] at this
end

end Lean4Lean.Labelled
