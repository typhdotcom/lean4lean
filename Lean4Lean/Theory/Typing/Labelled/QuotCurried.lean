import Lean4Lean.Theory.Typing.Labelled.RecSpec

/-! # The quotient's curried graphs

`Quot` is read as a curried graph along `α r` ending in the label-only shape `quot ls [α, r]`
(`quotOut`), as a type former is. `Quot.mk` is a curried graph with inputs along `α r a`, ending
in `qmk ls [α, r, a] y` with `y` below `a`'s input, or only `⊥` at a proposition (`mkOut`), as a
constructor is. `Quot.lift` is a curried graph with inputs along its six arguments whose leaf is
`f a` (`LiftWitness`): at the label `a` of the major premise's `qmk` input, read under its
element's approximant (`liftVal`), or, at a proposition, at any `a : α`. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- `Quot`'s arguments at levels `ls`. -/
abbrev quotArgTys (ls : List VLevel) : List VExpr := quotTy0.map (·.instL ls)
/-- `Quot.mk`'s arguments at levels `ls`. -/
abbrev mkArgTys (ls : List VLevel) : List VExpr := mkTy0.map (·.instL ls)
/-- `Quot.lift`'s arguments at levels `ls`. -/
abbrev liftArgTys (ls : List VLevel) : List VExpr := liftTy0.map (·.instL ls)
/-- The quotient rule's binders at levels `ls`. -/
abbrev quotCtx (ls : List VLevel) : List VExpr := quotCtx0.map (·.instL ls)

/-- The label-only quotient-type shape, at level `1`. -/
abbrev TShape.quotAtom (ls : List VLevel) (as : List VExpr) : TShape :=
  Shape.T (n := 1) (.quot ls as)

/-- A saturated application of `Quot` offers what is below its label-only shape. -/
def quotOut (ls : List VLevel) (Δ p : List VExpr) (m : TShape) : Prop :=
  m.LE Δ (TShape.quotAtom ls p)

/-- A `qmk` shape at the arguments `p` whose element is below the element's input: what a
saturated `Quot.mk` application offers, or `⊥`, and only `⊥` at a proposition. -/
def mkOut (ls : List VLevel) (rel : Bool) (Δ p : List VExpr) (xs : List TShape) (m : TShape) :
    Prop :=
  m.2 = .bot ∨ rel = true ∧ ∃ k ls' as y, m = Shape.T (n := k+1) (.qmk ls' as y) ∧
    MkLabelEq Δ ls' as ls p ∧ y.WF Δ ∧ List.Forall₂ (fun x z => TShape.LE Δ x.T z) [y] (xs.drop 2)

/-- The element's approximant of a `qmk` shape, `⊥` for any other shape. -/
def Shape.qmkVal {n} : Shape (n+1) → TShape
  | .qmk _ _ y => y.T
  | _ => TShape.bot

/-- The element's approximant of a `qmk` shape, `⊥` for any other shape. -/
def qmkVal : TShape → TShape
  | ⟨0, _⟩ => TShape.bot
  | ⟨_+1, s⟩ => s.qmkVal

/-- The stage `Quot.lift`'s leaf is read at: the first five arguments, and the element. -/
abbrev liftStage (ts : List VExpr) (a : VExpr) : VExpr.Subst :=
  Subst.dflt.consList (ts.take 5 ++ [a])

/-- The inputs `Quot.lift`'s leaf is read under: the first five, and the major premise's
element. -/
abbrev liftList (xs : List TShape) : List TShape := xs.take 5 ++ [qmkVal (xs.getD 5 TShape.bot)]

/-- **What a full path of a `Quot.lift` shape reduces at**: the element label `a` of the major
premise's `qmk` input, at labels related to the path's type and relation, or, at a proposition,
any `a` of the type. -/
def LiftWitness (Δ : List VExpr) (u : VLevel) (ts : List VExpr) (xs : List TShape) (a : VExpr) :
    Prop :=
  (Univ.mk u).rel = true ∧ (∃ k ls' as y, xs[5]? = some (Shape.T (n := k+1) (.qmk ls' as y)) ∧
    MkLabelEq Δ ls' as [u] (ts.take 2 ++ [a])) ∨
  (Univ.mk u).rel = false ∧ ∃ A, ts[0]? = some A ∧ Δ ⊢ a : A

theorem qmkVal_subst {τ : VExpr.Subst} : ∀ {x : TShape}, qmkVal (x.subst τ) = (qmkVal x).subst τ
  | ⟨0, s⟩ => by cases s <;> rfl
  | ⟨_+1, s⟩ => by cases s <;> rfl

theorem liftList_map {τ : VExpr.Subst} (xs : List TShape) :
    liftList (xs.map (·.subst τ)) = (liftList xs).map (·.subst τ) := by
  simp only [liftList, List.map_append, List.map_take, List.map_cons, List.map_nil]
  congr 2
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[5]? with
  | none => rfl
  | some x => exact qmkVal_subst

theorem liftStage_map {τ : VExpr.Subst} (ts : List VExpr) (a : VExpr) :
    liftStage (ts.map (·.subst τ)) (a.subst τ) = (liftStage ts a).comp τ := by
  simp [liftStage, VExpr.Subst.consList_comp, List.map_take]

theorem LiftWitness.subst {Δ Θ : List VExpr} (hΘ : ⊢ Θ) {τ : VExpr.Subst} (W : SubstEq Θ τ τ Δ)
    {u ts xs a} (h : LiftWitness Δ u ts xs a) :
    LiftWitness Θ u (ts.map (·.subst τ)) (xs.map (·.subst τ)) (a.subst τ) := by
  rcases h with ⟨hr, k, ls', as, y, hx, hl⟩ | ⟨hr, A, hA, ha⟩
  · refine .inl ⟨hr, k, ls', as.map (·.subst τ), y.subst τ, ?_, ?_⟩
    · rw [List.getElem?_map, hx]; rfl
    · have := hl.subst hΘ W
      simpa [List.map_take] using this
  · exact .inr ⟨hr, A.subst τ, by rw [List.getElem?_map, hA]; rfl, ha.Lsubst hΘ W⟩

/-! ## No other clause reads the quotient's names -/

theorem QuotSpec.not_rec (hq : QuotSpec) {n : Name} (hn : n ∈ quotNames) {d j Tj}
    (hr : RecSpec0 n d j Tj) : False :=
  hq.notRec n hn hr.ind.inducts (VInductDecl.allTypes_getElem?_of_types hr.ind.type) hr.name

theorem QuotSpec.not_recG (hq : QuotSpec) {n : Name} (hn : n ∈ quotNames) {d j Tj}
    (hr : RecSpecG n d j Tj) : False := by
  rcases hr with hr | hr
  · exact hq.not_rec hn hr.1
  · obtain ⟨s, t, hs⟩ := hr.1.blk; exact hq.notRec n hn hs hr.1.ty hr.1.name

theorem QuotSpec.not_ctor (hq : QuotSpec) {n : Name} (hn : n ∈ quotNames) {d t T c}
    (hc : CtorSpec n d t T c) : False :=
  hq.notCtor n hn hc.1

theorem QuotSpec.not_ind (hq : QuotSpec) {n : Name} (hn : n ∈ quotNames) {d t T}
    (hT : IndSpec n d t T) : False := by
  have := (hq.inducts n hn).symm.trans hT.inducts; cases this

theorem QuotSpec.not_δ (hq : QuotSpec) {n : Name} (hn : n ∈ quotNames) {b : VExpr}
    (h : LModel.δ n = some b) : False := by
  have := (hq.δ n hn).symm.trans h; cases this

theorem quot_mem : ``Quot ∈ quotNames := .head _
theorem quotMk_mem : ``Quot.mk ∈ quotNames := .tail _ (.head _)
theorem quotLift_mem : ``Quot.lift ∈ quotNames := .tail _ (.tail _ (.head _))
theorem quotInd_mem : ``Quot.ind ∈ quotNames := .tail _ (.tail _ (.tail _ (.head _)))

/-! ## `Quot`'s family -/

theorem TShape.le_quotAtom {Δ : List VExpr} {m : TShape} {ls : List VLevel} {as : List VExpr}
    (h : m.LE Δ (TShape.quotAtom ls as)) :
    m.2 = .bot ∨ ∃ k ls' as', m = Shape.T (n := k+1) (.quot ls' as') ∧
      QuotLabelEq Δ ls' as' ls as := by
  obtain ⟨n, x⟩ := m
  obtain ⟨M, _, hnM, h2⟩ := TShape.LE.at_succ (s := x) (t := (Shape.quot ls as : Shape 1)) h
  cases n with
  | zero => cases x with | bot => exact .inl rfl | sort => cases h2
  | succ n =>
    cases x with
    | bot => exact .inl rfl
    | quot ls' as' => exact .inr ⟨n, ls', as', rfl, h2⟩
    | _ => cases h2

theorem TShape.quotAtom_le {Δ : List VExpr} {ls ls' : List VLevel} {as as' : List VExpr}
    (h : QuotLabelEq Δ ls as ls' as') :
    (TShape.quotAtom ls as).LE Δ (TShape.quotAtom ls' as') := TShape.LE.T.2 h

theorem TShape.WF.quotAtom {Δ : List VExpr} {ls : List VLevel} {as : List VExpr}
    (h : QuotLabelEq Δ ls as ls as) : (TShape.quotAtom ls as).WF Δ := ⟨h, trivial⟩

section
variable (hq : QuotSpec) {ls : List VLevel} {u : VLevel} (hls : ls = [u]) (hu : u.WF LModel.U)
include hq hls hu

theorem QuotSpec.lsWF : ∀ l ∈ ls, l.WF LModel.U := by
  subst hls; simpa using hu

theorem QuotSpec.quotArgTele : ⊢ (quotArgTys ls).reverse := by
  rw [← List.map_reverse]; exact hq.quotTele.instL (hq.lsWF hls hu)

theorem QuotSpec.mkArgTele : ⊢ (mkArgTys ls).reverse := by
  rw [← List.map_reverse]; exact hq.mkTele.instL (hq.lsWF hls hu)

theorem QuotSpec.quotArgsEq {Δ p p'} (h : ArgsEq Δ (quotArgTys ls) p p') :
    QuotLabelEq Δ ls p ls p' := by
  refine ⟨hq, by simp [hls], forall₂_equiv_refl ls, hq.lsWF hls hu, hq.lsWF hls hu, ?_, ?_, h.2.2⟩
  · simpa using h.1
  · simpa using h.2.1

theorem QuotSpec.mkArgsEq {Δ p p'} (h : ArgsEq Δ (mkArgTys ls) p p') :
    MkLabelEq Δ ls p ls p' := by
  refine ⟨hq, by simp [hls], forall₂_equiv_refl ls, hq.lsWF hls hu, hq.lsWF hls hu, ?_, ?_, h.2.2⟩
  · simpa using h.1
  · simpa using h.2.1

theorem QuotSpec.curriedOut : CurriedOut (quotOut ls) (quotArgTys ls) where
  bot := TShape.bot_le' rfl
  mono hΔ hle h := hle.trans hΔ h
  lift hΔ hk h := (TShape.LE.lift_le hΔ hk h.wf).trans hΔ h
  join hΔ hx hy := TShape.join_T ▸ TShape.join_le hΔ hx hy
  subst hΘ V h := TShape.LE.subst hΘ V h
  compat hΔ hp hx hy := by
    have hl := hq.quotArgsEq hls hu hp
    have hy' := hy.trans hΔ (TShape.quotAtom_le (hl.symm hΔ))
    exact TShape.Compat.T.1 (TShape.Compat.of_common_upper hΔ (TShape.WF.quotAtom hl.refl_l) hx hy')
  congr hΔ hp h := h.trans hΔ (TShape.quotAtom_le (hq.quotArgsEq hls hu hp))

end

/-! ## `Quot.mk`'s family -/

/-- Below a `qmk` shape is `⊥`, or a `qmk` shape at equal labels whose element is below. -/
theorem TShape.le_qmk {Δ : List VExpr} (hΔ : ⊢ Δ) {m : TShape} {k} {ls : List VLevel}
    {as : List VExpr} {y : Shape k}
    (h : m.LE Δ (Shape.T (n := k+1) (.qmk ls as y))) :
    m.2 = .bot ∨ ∃ j ls' as' y', m = Shape.T (n := j+1) (.qmk ls' as' y') ∧
      MkLabelEq Δ ls' as' ls as ∧ TShape.LE Δ y'.T y.T := by
  obtain ⟨n, x⟩ := m
  obtain ⟨M, hkM, hnM, h2⟩ := TShape.LE.at_succ (s := x) h
  cases n with
  | zero => cases x with | bot => exact .inl rfl | sort => cases h2
  | succ n =>
    cases x with
    | bot => exact .inl rfl
    | qmk ls' as' y' =>
      refine .inr ⟨n, ls', as', y', rfl, h2.1, ?_⟩
      exact (TShape.LE.def hΔ (Nat.le_of_succ_le_succ hnM) hkM).2 h2.2
    | _ => cases h2

section
variable (hq : QuotSpec) {ls : List VLevel} {u : VLevel} (hls : ls = [u]) (hu : u.WF LModel.U)
include hq hls hu

theorem QuotSpec.mkCurriedOut (rel : Bool) : CurriedIOut (mkOut ls rel) (mkArgTys ls) where
  bot := .inl (by cases ‹Nat› <;> rfl)
  mono {Δ p xs m m'} hΔ hle h := by
    rcases h with hb | ⟨hr, k, ls', as, y, rfl, hl, hw, hf⟩
    · exact .inl (TShape.le_bot hΔ hb hle)
    rcases TShape.le_qmk hΔ hle with hb | ⟨j, ls'', as', y', rfl, hl', hy'⟩
    · exact .inl hb
    have hw' := hle.wf
    exact .inr ⟨hr, j, ls'', as', y', rfl, hl'.trans hΔ hl, hw'.2,
      Forall₂.comp (R := fun a b : Shape _ => TShape.LE Δ a.T b.T) (.cons hy' .nil) hf
        fun _ _ _ a b => TShape.LE.trans hΔ a b⟩
  lift {Δ p xs m K} hΔ hK hwm h := by
    rcases h with hb | ⟨hr, k, ls', as, y, rfl, hl, hw, hf⟩
    · exact .inl (show Shape.lift K m.2 = .bot by rw [hb]; exact Shape.lift_bot)
    cases K with
    | zero => exact .inl rfl
    | succ K =>
      have hk : k ≤ K := Nat.le_of_succ_le_succ hK
      exact .inr ⟨hr, K, ls', as, y.lift K, rfl, hl, (Shape.lift_wf hk).2 hw,
        Forall₂.comp (R := fun a b : Shape _ => TShape.LE Δ a.T b.T)
          (.cons (TShape.lift_le_self hΔ hk hw) .nil) hf fun _ _ _ a b => TShape.LE.trans hΔ a b⟩
  join {Δ p xs n x y} hΔ _ hc hwx hwy hx hy := by
    rcases hx with hb | ⟨hr, k, ls', as, z, hxe, hl, hw, hf⟩
    · have : x = .bot := hb; subst this; rwa [Shape.bot_join]
    rcases hy with hb | ⟨-, k', ls'', as', z', hye, -, hw', hf'⟩
    · have : y = .bot := hb; subst this; rw [Shape.join_bot]
      exact .inr ⟨hr, k, ls', as, z, hxe, hl, hw, hf⟩
    cases hxe; cases hye
    exact .inr ⟨hr, k, ls', as, z.join z', rfl, hl, Shape.WF.join hΔ hc.2 hw hw',
      Forall₂.zipWith_left (f := Shape.join) hf hf' fun _ _ _ a b => TShape.join_T ▸ TShape.join_le hΔ a b⟩
  subst {Δ Θ τ p xs m} hΘ V h := by
    rcases h with hb | ⟨hr, k, ls', as, y, rfl, hl, hw, hf⟩
    · exact .inl (show Shape.subst m.2 τ = .bot by rw [hb]; exact Shape.subst_bot)
    refine .inr ⟨hr, k, ls', _, y.subst τ, rfl, hl.subst hΘ V, hw.subst hΘ V, ?_⟩
    rw [← List.map_drop]
    exact (Forall₂.map_iff (R := fun x z => TShape.LE Θ x.T z) (f := (Shape.subst · τ))
      (l := [y])).2 (Forall₂.imp hf fun _ _ _ _ hab => hab.subst hΘ V)
  congr {Δ p p' xs m} hΔ hp h := by
    rcases h with hb | ⟨hr, k, ls', as, y, rfl, hl, hw, hf⟩
    · exact .inl hb
    exact .inr ⟨hr, k, ls', as, y, rfl, hl.trans hΔ (hq.mkArgsEq hls hu hp), hw, hf⟩
  inp {Δ p xs xs' m} hΔ hx h := by
    rcases h with hb | ⟨hr, k, ls', as, y, rfl, hl, hw, hf⟩
    · exact .inl hb
    exact .inr ⟨hr, k, ls', as, y, rfl, hl, hw,
      Forall₂.comp hf (Forall₂.drop _ hx) fun _ _ _ a b => a.trans hΔ b⟩

theorem QuotSpec.mkCurriedOut_compat (rel : Bool) :
    CurriedICompat (mkOut ls rel) (mkArgTys ls) := by
  intro Δ p p' xs xs' n x y hΔ hp hxs _ _ hx hy
  rcases hx with hb | ⟨-, k, ls', as, z, hxe, hl, hw, hf⟩
  · have : x = .bot := hb; subst this; exact .bot_left
  rcases hy with hb | ⟨-, k', ls'', as', z', hye, hl', hw', hf'⟩
  · have : y = .bot := hb; subst this; exact .bot_right
  cases hxe; cases hye
  refine ⟨hl.trans hΔ ((hq.mkArgsEq hls hu hp).trans hΔ (hl'.symm hΔ)), ?_⟩
  have := Forall₂.three hf hf' (Forall₂.drop 2 hxs) fun a b z w ha hb hzw =>
    TShape.Compat.T.1 (((hzw.anti_right hΔ hb).symm hΔ).anti_right hΔ ha |>.symm hΔ)
  cases this with | cons h _ => exact h

end

end Lean4Lean.Labelled
