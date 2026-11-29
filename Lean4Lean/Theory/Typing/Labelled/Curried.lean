import Lean4Lean.Theory.Typing.Labelled.HasType

/-! # Curried constants

A constant that takes arguments and has no unfolding, such as an inductive type former, is
interpreted as a **curried graph**: one λ-binder per entry of its argument telescope, each entry
labelled by an argument and carrying its approximant as an input, and once the telescope is used
up, what the saturated application offers at those arguments and inputs (`out`). Partial and full
applications are then ordinary graph lookups (`Interp.app`), and η holds because the constant
itself already has λ-shaped approximants.

`CurriedI out Δ p xs Rs m` says `m` is such a shape for the telescope `Rs` still to be applied,
after the arguments `p` and inputs `xs` (outermost first); the entry types are read at the
arguments so far. `CurriedIOut` is what `out` has to satisfy for the family to be closed under the
operations the model performs: substitution, lifting, joins, and moving the arguments along a
definitional equality. A constructor's saturated application has its arguments' approximants as
fields (`ctorOut`). `Curried out Δ p Rs m` (with `CurriedOut`) is the same without inputs, every
entry's input `⊥`; `Quot` is read with it. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- Arguments for the telescope `Q` (outermost first), pairwise definitionally equal. -/
def ArgsEq (Δ Q p p' : List VExpr) : Prop :=
  p.length = Q.length ∧ p'.length = Q.length ∧
    SubstEq Δ (Subst.dflt.consList p) (Subst.dflt.consList p') Q.reverse

theorem ArgsEq.nil {Δ : List VExpr} : ArgsEq Δ [] [] [] := ⟨rfl, rfl, .nil⟩

theorem ArgsEq.left {Δ Q p p' : List VExpr} (h : ArgsEq Δ Q p p') : ArgsEq Δ Q p p :=
  ⟨h.1, h.1, h.2.2.left⟩

theorem ArgsEq.snoc {Δ Q p p' : List VExpr} {R a a' : VExpr} {u : VLevel}
    (h : ArgsEq Δ Q p p') (hR : Q.reverse ⊢ R : .sort u)
    (ha : Δ ⊢ a ≡ a' : R.subst (Subst.dflt.consList p)) :
    ArgsEq Δ (Q ++ [R]) (p ++ [a]) (p' ++ [a']) := by
  refine ⟨by simp [h.1], by simp [h.2.1], ?_⟩
  rw [Subst.consList_concat, Subst.consList_concat, List.reverse_append]
  exact .cons h.2.2 hR ha

theorem ArgsEq.subst {Δ Θ Q p p' : List VExpr} {τ : VExpr.Subst} (hΘ : ⊢ Θ)
    (V : SubstEq Θ τ τ Δ) (h : ArgsEq Δ Q p p') :
    ArgsEq Θ Q (p.map (·.subst τ)) (p'.map (·.subst τ)) := by
  refine ⟨by simp [h.1], by simp [h.2.1], ?_⟩
  have := SubstEq.comp hΘ V h.2.2
  simpa [VExpr.Subst.consList_comp] using this

theorem subst_consList_map {R : VExpr} {p : List VExpr} {τ : VExpr.Subst} :
    (R.subst (Subst.dflt.consList p)).subst τ = R.subst (Subst.dflt.consList (p.map (·.subst τ))) := by
  rw [subst_subst, VExpr.Subst.consList_comp, VExpr.Subst.dflt_comp]

/-- An entry of a telescope is a type over the entries before it. -/
theorem tele_entry {Q Rs : List VExpr} {R : VExpr} (h : ⊢ (Q ++ R :: Rs).reverse) :
    ∃ u, Q.reverse ⊢ R : .sort u := by
  have : OnCtx (Rs.reverse ++ R :: Q.reverse) (LModel.env.IsType LModel.U) := by simpa using h
  exact (onCtx_append_right this).2

/-- The curried-graph family. -/
def Curried (out : List VExpr → List VExpr → TShape → Prop) (Δ : List VExpr) :
    List VExpr → List VExpr → TShape → Prop
  | p, [], m => out Δ p m
  | p, R :: Rs, m => m.2 = .bot ∨ ∃ n A g, m = Shape.T (n := n+1) (.lam A g) ∧
      TyEq Δ A (R.subst (Subst.dflt.consList p)) ∧
      ∀ e ∈ g, e.inp = .bot ∧ Curried out Δ (p ++ [e.tm]) Rs e.out.T

/-- What the saturated application has to satisfy, for a telescope `Ts`. -/
structure CurriedOut (out : List VExpr → List VExpr → TShape → Prop) (Ts : List VExpr) : Prop where
  bot : ∀ {Δ p n}, out Δ p (Shape.T (n := n) .bot)
  mono : ∀ {Δ p m m'}, ⊢ Δ → m'.LE Δ m → out Δ p m → out Δ p m'
  lift : ∀ {Δ p m k}, ⊢ Δ → m.1 ≤ k → out Δ p m → out Δ p (m.lift k)
  join : ∀ {Δ p n} {x y : Shape n}, ⊢ Δ → out Δ p x.T → out Δ p y.T → out Δ p (x.join y).T
  subst : ∀ {Δ Θ τ p m}, ⊢ Θ → SubstEq Θ τ τ Δ → out Δ p m →
    out Θ (p.map (·.subst τ)) (m.subst τ)
  compat : ∀ {Δ p p' n} {x y : Shape n}, ⊢ Δ → ArgsEq Δ Ts p p' → out Δ p x.T → out Δ p' y.T →
    x.Compat Δ y
  congr : ∀ {Δ p p' m}, ⊢ Δ → ArgsEq Δ Ts p p' → out Δ p m → out Δ p' m

namespace Curried
variable {out : List VExpr → List VExpr → TShape → Prop} {Ts : List VExpr}

theorem bot (O : CurriedOut out Ts) {Δ p : List VExpr} :
    ∀ {Rs n}, Curried out Δ p Rs (Shape.T (n := n) .bot)
  | [], _ => O.bot
  | _ :: _, _ => .inl rfl

theorem of_eq_bot (O : CurriedOut out Ts) {Δ p Rs : List VExpr} {m : TShape} (h : m.2 = .bot) :
    Curried out Δ p Rs m := by
  obtain ⟨n, s⟩ := m; have h' : s = .bot := h; subst h'; exact bot O

protected theorem subst (O : CurriedOut out Ts) {Δ Θ : List VExpr} {τ : VExpr.Subst} (hΘ : ⊢ Θ)
    (V : SubstEq Θ τ τ Δ) :
    ∀ {Rs p m}, Curried out Δ p Rs m → Curried out Θ (p.map (·.subst τ)) Rs (m.subst τ)
  | [], _, _, h => O.subst hΘ V h
  | _ :: _, p, m, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · left; show Shape.subst m.2 τ = Shape.bot; rw [h]; exact Shape.subst_bot
    refine .inr ⟨n, A.subst τ, ShapeFun.subst (Shape.subst · τ) τ g, rfl, ?_, fun e he => ?_⟩
    · have := hA.subst hΘ V; rwa [subst_consList_map] at this
    obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_subst.1 he
    obtain ⟨hinp, hrest⟩ := hg e₀ he₀
    refine ⟨by simp [hinp], ?_⟩
    have := Curried.subst O hΘ V hrest
    rwa [List.map_append, List.map_singleton] at this

protected theorem lift (O : CurriedOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {Rs p m k}, m.1 ≤ k → Curried out Δ p Rs m → Curried out Δ p Rs (m.lift k)
  | [], _, _, _, hk, h => O.lift hΔ hk h
  | _ :: _, p, m, k, hk, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · left; show Shape.lift k m.2 = Shape.bot; rw [h]; exact Shape.lift_bot
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine .inr ⟨k, A, ShapeFun.lift (Shape.lift k) g, rfl, hA, fun e he => ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_lift.1 he
    obtain ⟨hinp, hrest⟩ := hg e₀ he₀
    exact ⟨by simp [hinp], Curried.lift O hΔ (Nat.le_of_succ_le_succ hk) hrest⟩

theorem join_at (O : CurriedOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {Rs p n} {x y : Shape n}, Curried out Δ p Rs x.T → Curried out Δ p Rs y.T →
      Curried out Δ p Rs (x.join y).T
  | [], _, _, _, _, hx, hy => O.join hΔ hx hy
  | _ :: _, _, _, x, y, hx, hy => by
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rwa [Shape.bot_join]
    rcases hy with hy | ⟨n', A', g', hye, hA', hg'⟩
    · have hy' : y = .bot := hy; subst hy'; rw [Shape.join_bot]; exact .inr ⟨n, A, g, hxe, hA, hg⟩
    cases hxe; cases hye
    refine .inr ⟨n, A, g ++ g', rfl, hA, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact hg e he
    · exact hg' e he

theorem join (O : CurriedOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) {Rs p} {a b : TShape}
    (ha : Curried out Δ p Rs a) (hb : Curried out Δ p Rs b) :
    Curried out Δ p Rs (a.join b) :=
  join_at O hΔ (Curried.lift O hΔ (Nat.le_max_left ..) ha)
    (Curried.lift O hΔ (Nat.le_max_right ..) hb)

/-- **Two curried shapes at related arguments are compatible**, at any common level. -/
theorem compat_at (O : CurriedOut out Ts) (hTs : ⊢ Ts.reverse) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {Δ p p' n} {x y : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p' → Curried out Δ p Rs x.T → Curried out Δ p' Rs y.T → x.Compat Δ y
  | [], Q, hQ, _, _, _, _, _, _, hΔ, hp, hx, hy => by
    simp only [List.append_nil] at hQ; subst hQ; exact O.compat hΔ hp hx hy
  | R :: Rs, Q, hQ, Δ, p, p', _, x, y, hΔ, hp, hx, hy => by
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
    exact compat_at O hTs Rs (Q ++ [R]) (by simp [← hQ]) hΘ hp'
      (Curried.subst O hΘ V (hg e he).2) (Curried.subst O hΘ V (hg' e' he').2)

theorem compat (O : CurriedOut out Ts) (hTs : ⊢ Ts.reverse) {Rs Q : List VExpr}
    (hQ : Q ++ Rs = Ts) {Δ p p'} {a b : TShape} (hΔ : ⊢ Δ) (hp : ArgsEq Δ Q p p')
    (ha : Curried out Δ p Rs a) (hb : Curried out Δ p' Rs b) : a.Compat Δ b :=
  compat_at O hTs Rs Q hQ hΔ hp (Curried.lift O hΔ (Nat.le_max_left ..) ha)
    (Curried.lift O hΔ (Nat.le_max_right ..) hb)

/-- **The arguments move along a definitional equality.** The entries' labels are typed, which
is what the shape's well-formedness says. -/
theorem congr (O : CurriedOut out Ts) (hTs : ⊢ Ts.reverse) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {Δ p p'} {m : TShape}, ⊢ Δ → ArgsEq Δ Q p p' →
      m.WF Δ → Curried out Δ p Rs m → Curried out Δ p' Rs m
  | [], Q, hQ, _, _, _, _, hΔ, hp, _, h => by
    simp only [List.append_nil] at hQ; subst hQ; exact O.congr hΔ hp h
  | R :: Rs, Q, hQ, Δ, p, p', m, hΔ, hp, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hRR : TyEq Δ (R.subst (Subst.dflt.consList p)) (R.subst (Subst.dflt.consList p')) :=
      .step (hR.Lsubst' hΔ hp.2.2)
    refine .inr ⟨n, A, g, rfl, hA.trans hRR, fun e he => ⟨(hg e he).1, ?_⟩⟩
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    exact congr O hTs Rs (Q ++ [R]) (by simp [← hQ]) hΔ (hp.snoc hR (hA.defeqDF htm))
      hout (hg e he).2

/-- **A lookup in a curried graph** at a typed argument is below a curried shape at the
arguments extended by it. -/
theorem eval (O : CurriedOut out Ts) (hTs : ⊢ Ts.reverse) {R : VExpr} {Rs Q : List VExpr}
    (hQ : Q ++ R :: Rs = Ts) {Δ p : List VExpr} {n} {A : VExpr} {g : ShapeFun n} (hΔ : ⊢ Δ)
    (hp : ArgsEq Δ Q p p) (hw : (Shape.lam A g : Shape (n+1)).WF Δ)
    (hc : Curried out Δ p (R :: Rs) (Shape.T (n := n+1) (.lam A g))) {q : VExpr} {x y : TShape}
    (hq : Δ ⊢ q : R.subst (Subst.dflt.consList p))
    (h : TEvaluates Δ g A q x y) :
    ∃ c, c.WF Δ ∧ Curried out Δ (p ++ [q]) Rs c ∧ y.LE Δ c := by
  rcases hc with hc | ⟨n', A', g', he, hA, hg⟩
  · cases hc
  cases he
  obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
  have hQ' : (Q ++ [R]) ++ Rs = Ts := by simp [← hQ]
  have hpq : ArgsEq Δ (Q ++ [R]) (p ++ [q]) (p ++ [q]) := hp.snoc hR hq
  induction h with
  | bot => exact ⟨_, TShape.WF.bot, bot O, .refl TShape.WF.bot⟩
  | entry e he hlab _ =>
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    refine ⟨e.out.T, hout, ?_, .refl hout⟩
    exact congr O hTs Rs (Q ++ [R]) hQ' hΔ (hp.snoc hR (hA.defeqDF hlab.2)) hout (hg e he).2
  | lower hle _ ih =>
    obtain ⟨c, hwc, hc, hle'⟩ := ih
    exact ⟨c, hwc, hc, hle.trans hΔ hle'⟩
  | join _ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hw₁, hc₁, hle₁⟩ := ih₁
    obtain ⟨c₂, hw₂, hc₂, hle₂⟩ := ih₂
    have hcc := compat O hTs hQ' hΔ hpq hc₁ hc₂
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hw₁ hw₂ hcc
    exact ⟨_, hw₁.join hΔ hcc hw₂, join O hΔ hc₁ hc₂,
      TShape.join_le hΔ (hle₁.trans hΔ hl₁) (hle₂.trans hΔ hl₂)⟩

end Curried

/-- A telescope ending in a type is a type. -/
theorem foralls_typed : ∀ (Rs : List VExpr) {Γ : List VExpr} {B : VExpr} {l : VLevel},
    ⊢ (Rs.reverse ++ Γ) → (Rs.reverse ++ Γ) ⊢ B : .sort l →
      ∃ u, Γ ⊢ .foralls Rs B : .sort u
  | [], _, _, _, _, h => ⟨_, h⟩
  | R :: Rs, Γ, B, l, hc, h => by
    have hc' : ⊢ (Rs.reverse ++ R :: Γ) := by simpa using hc
    have h' : (Rs.reverse ++ R :: Γ) ⊢ B : .sort l := by simpa using h
    obtain ⟨_, hB⟩ := foralls_typed Rs hc' h'
    obtain ⟨_, hR⟩ := (onCtx_append_right hc').2
    exact ⟨_, .forallEDF hR hB⟩


/-! ## The inductive type former's telescope -/

theorem indArgTys_reverse {d : VInductDecl} {T : VInductiveType} {ls : List VLevel} :
    (indArgTys d T ls).reverse = indTele d T ls := by
  rw [indTele_eq]; simp [indArgTys, List.map_reverse]

theorem IndSpec.argTele {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) : ⊢ (indArgTys d T ls).reverse :=
  indArgTys_reverse ▸ hT.tele hls

/-- The fields' telescope over the parameters. -/
theorem IndSpec.fields_typed0 {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {c} (hc : T.ctors = [c]) :
    ∃ u, (d.params.map (·.instL ls)).reverse ⊢
      .foralls (c.fields.map (·.type.instL ls)) (.sort (.succ .zero)) : .sort u := by
  have hprop {Γ : List VExpr} : Γ ⊢ VExpr.sort (.succ .zero) : .sort (.succ (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_def'.2 rfl)
  have h1 := (hT.fields hc).instL hls
  have hctx : ⊢ (((c.fields.map (·.type)).map (·.instL ls)).reverse ++
      (d.params.map (·.instL ls)).reverse) := by
    simpa [List.map_reverse] using h1
  obtain ⟨u, hF⟩ := foralls_typed _ hctx hprop
  exact ⟨u, by simpa [List.map_map, Function.comp_def] using hF⟩

/-- A one-constructor type's field code is its fields' telescope weakened past the indices. -/
theorem indFields_eq_liftN {T : VInductiveType} {c : VConstructor} (hc : T.ctors = [c])
    (ls : List VLevel) : indFields T ls =
      (VExpr.foralls (c.fields.map (·.type.instL ls)) (.sort (.succ .zero))).liftN
        T.indices.length := by
  simp only [indFields, indFields0, hc]
  cases h : T.indices <;>
    simp [instL_foralls', VExpr.instL, VLevel.inst, List.map_map, Function.comp_def]

/-- The fields' telescope is a type over the parameters and indices. -/
theorem IndSpec.fields_typed {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) :
    ∃ u, (indArgTys d T ls).reverse ⊢ indFields T ls : .sort u := by
  have hprop {Γ : List VExpr} : Γ ⊢ VExpr.sort (.succ .zero) : .sort (.succ (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_def'.2 rfl)
  rcases single_or_not T.ctors with hc | hc
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨u, hF⟩ := hT.fields_typed0 hls hc
    have W : Ctx.LiftN (T.indices.map (·.instL ls)).length 0 (d.params.map (·.instL ls)).reverse
        (indArgTys d T ls).reverse := by
      have := Ctx.LiftN.zero (n := (T.indices.map (·.instL ls)).length)
        (Γ := (d.params.map (·.instL ls)).reverse) (T.indices.map (·.instL ls)).reverse (by simp)
      simpa [indArgTys, List.map_append, List.reverse_append] using this
    refine ⟨u, ?_⟩
    rw [indFields_eq_liftN hc]
    simpa [VExpr.liftN] using hF.weakN henv W
  · unfold indFields indFields0
    split
    · exact absurd ⟨_, ‹T.ctors = [_]›⟩ hc
    · exact absurd ⟨_, ‹T.ctors = [_]›⟩ hc
    · exact ⟨_, by simpa [VExpr.instL, VLevel.inst] using hprop⟩

theorem IndSpec.argsEq {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) {Δ p p'}
    (h : ArgsEq Δ (indArgTys d T ls) p p') : IndLabelEq Δ s ls p s ls p' := by
  refine ⟨rfl, forall₂_equiv_refl ls, d, t, T, hT, hls, hls, hlen, ?_, ?_, ?_⟩
  · simpa using h.1
  · simpa using h.2.1
  · exact indArgTys_reverse ▸ h.2.2

theorem TShape.WF.indAtom {Δ : List VExpr} {s : Name} {ls : List VLevel} {as : List VExpr}
    (h : IndLabelEq Δ s ls as s ls as) : (TShape.indAtom s ls as).WF Δ := ⟨h, trivial, trivial⟩

end Lean4Lean.Labelled

/-! ## Curried graphs -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- The curried-graph family, with inputs. -/
def CurriedI (out : List VExpr → List VExpr → List TShape → TShape → Prop) (Δ : List VExpr) :
    List VExpr → List TShape → List VExpr → TShape → Prop
  | p, xs, [], m => out Δ p xs m
  | p, xs, R :: Rs, m => m.2 = .bot ∨ ∃ n A g, m = Shape.T (n := n+1) (.lam A g) ∧
      TyEq Δ A (R.subst (Subst.dflt.consList p)) ∧
      ∀ e ∈ g, CurriedI out Δ (p ++ [e.tm]) (xs ++ [e.inp.T]) Rs e.out.T

/-- What the saturated application has to satisfy, for a telescope `Ts`. -/
structure CurriedIOut (out : List VExpr → List VExpr → List TShape → TShape → Prop)
    (Ts : List VExpr) : Prop where
  bot : ∀ {Δ p xs n}, out Δ p xs (Shape.T (n := n) .bot)
  mono : ∀ {Δ p xs m m'}, ⊢ Δ → m'.LE Δ m → out Δ p xs m → out Δ p xs m'
  lift : ∀ {Δ p xs m k}, ⊢ Δ → m.1 ≤ k → m.WF Δ → out Δ p xs m → out Δ p xs (m.lift k)
  join : ∀ {Δ p xs n} {x y : Shape n}, ⊢ Δ → (∀ z ∈ xs, z.WF Δ) → x.Compat Δ y → x.WF Δ →
    y.WF Δ → out Δ p xs x.T → out Δ p xs y.T → out Δ p xs (x.join y).T
  subst : ∀ {Δ Θ τ p xs m}, ⊢ Θ → SubstEq Θ τ τ Δ → out Δ p xs m →
    out Θ (p.map (·.subst τ)) (xs.map (·.subst τ)) (m.subst τ)
  congr : ∀ {Δ p p' xs m}, ⊢ Δ → ArgsEq Δ Ts p p' → out Δ p xs m → out Δ p' xs m
  inp : ∀ {Δ p xs xs' m}, ⊢ Δ → List.Forall₂ (TShape.LE Δ) xs xs' → out Δ p xs m →
    out Δ p xs' m

/-- Saturated applications at related arguments and compatible inputs are compatible. -/
def CurriedICompat (out : List VExpr → List VExpr → List TShape → TShape → Prop)
    (Ts : List VExpr) : Prop :=
  ∀ {Δ p p' xs xs' n} {x y : Shape n}, ⊢ Δ → ArgsEq Δ Ts p p' →
    List.Forall₂ (TShape.Compat Δ) xs xs' → (∀ z ∈ xs, z.WF Δ) → (∀ z ∈ xs', z.WF Δ) →
    out Δ p xs x.T → out Δ p' xs' y.T → x.Compat Δ y

/-- The family with nothing asked of the saturated application. -/
theorem CurriedIOut.true {Ts : List VExpr} : CurriedIOut (fun _ _ _ _ => True) Ts where
  bot := trivial
  mono _ _ _ := trivial
  lift _ _ _ _ := trivial
  join _ _ _ _ _ _ _ := trivial
  subst _ _ _ := trivial
  congr _ _ _ := trivial
  inp _ _ _ := trivial

theorem Forall₂.append_single {α β : Type _} {R : α → β → Prop} {l : List α} {l' : List β}
    {a : α} {b : β} (h : List.Forall₂ R l l') (hab : R a b) :
    List.Forall₂ R (l ++ [a]) (l' ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

namespace CurriedI
variable {out : List VExpr → List VExpr → List TShape → TShape → Prop} {Ts : List VExpr}

theorem bot (O : CurriedIOut out Ts) {Δ p : List VExpr} {xs : List TShape} :
    ∀ {Rs n}, CurriedI out Δ p xs Rs (Shape.T (n := n) .bot)
  | [], _ => O.bot
  | _ :: _, _ => .inl rfl

theorem of_eq_bot (O : CurriedIOut out Ts) {Δ p Rs : List VExpr} {xs : List TShape} {m : TShape}
    (h : m.2 = .bot) : CurriedI out Δ p xs Rs m := by
  obtain ⟨n, s⟩ := m; have h' : s = .bot := h; subst h'; exact bot O

protected theorem subst (O : CurriedIOut out Ts) {Δ Θ : List VExpr} {τ : VExpr.Subst} (hΘ : ⊢ Θ)
    (V : SubstEq Θ τ τ Δ) :
    ∀ {Rs p xs m}, CurriedI out Δ p xs Rs m →
      CurriedI out Θ (p.map (·.subst τ)) (xs.map (·.subst τ)) Rs (m.subst τ)
  | [], _, _, _, h => O.subst hΘ V h
  | _ :: _, p, xs, m, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · left; show Shape.subst m.2 τ = Shape.bot; rw [h]; exact Shape.subst_bot
    refine .inr ⟨n, A.subst τ, ShapeFun.subst (Shape.subst · τ) τ g, rfl, ?_, fun e he => ?_⟩
    · have := hA.subst hΘ V; rwa [subst_consList_map] at this
    obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_subst.1 he
    have := CurriedI.subst O hΘ V (hg e₀ he₀)
    rwa [List.map_append, List.map_append, List.map_singleton, List.map_singleton] at this

/-- **The inputs grow**, keeping the shape: a lookup at a bigger input reaches the same entries. -/
theorem inp_mono (O : CurriedIOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {Rs p xs xs' m}, List.Forall₂ (TShape.LE Δ) xs xs' → m.WF Δ → CurriedI out Δ p xs Rs m →
      CurriedI out Δ p xs' Rs m
  | [], _, _, _, _, hx, _, h => O.inp hΔ hx h
  | _ :: _, p, xs, xs', m, hx, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    refine .inr ⟨n, A, g, rfl, hA, fun e he => ?_⟩
    have ⟨_, _, hinp, hout⟩ := hw.2.2.1.1 e he
    exact inp_mono O hΔ (Forall₂.append_single hx (.refl hinp)) hout (hg e he)

protected theorem lift (O : CurriedIOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {Rs p xs m k}, (∀ x ∈ xs, x.WF Δ) → m.1 ≤ k → m.WF Δ → CurriedI out Δ p xs Rs m →
      CurriedI out Δ p xs Rs (m.lift k)
  | [], _, _, _, _, _, hk, hw, h => O.lift hΔ hk hw h
  | _ :: _, p, xs, m, k, hxs, hk, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · left; show Shape.lift k m.2 = Shape.bot; rw [h]; exact Shape.lift_bot
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine .inr ⟨k, A, ShapeFun.lift (Shape.lift k) g, rfl, hA, fun e he => ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_lift.1 he
    have hk' : n ≤ k := Nat.le_of_succ_le_succ hk
    have ⟨_, _, hinp, hout⟩ := hw.2.2.1.1 e₀ he₀
    have hxs' : ∀ x ∈ xs ++ [e₀.inp.T], x.WF Δ := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hxs x hx
      · cases List.mem_singleton.1 hx; exact hinp
    have h := CurriedI.lift O hΔ (k := k) (m := e₀.out.T) hxs' hk' hout (hg e₀ he₀)
    -- the input is now recorded lifted, which is order-equivalent
    refine inp_mono O hΔ ?_ ((Shape.lift_wf hk').2 hout) h
    exact Forall₂.append_single (Forall₂.of_refl fun x hx => .refl (hxs x hx))
      (TShape.self_le_lift hΔ hk' hinp)

theorem join_at (O : CurriedIOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {Rs p xs n} {x y : Shape n}, (∀ z ∈ xs, z.WF Δ) → x.Compat Δ y → x.WF Δ → y.WF Δ →
      CurriedI out Δ p xs Rs x.T → CurriedI out Δ p xs Rs y.T →
      CurriedI out Δ p xs Rs (x.join y).T
  | [], _, _, _, _, _, hxs, hc, hwx, hwy, hx, hy => O.join hΔ hxs hc hwx hwy hx hy
  | _ :: _, _, _, _, x, y, _, _, _, _, hx, hy => by
    rcases hx with hx | ⟨n, A, g, hxe, hA, hg⟩
    · have hx' : x = .bot := hx; subst hx'; rwa [Shape.bot_join]
    rcases hy with hy | ⟨n', A', g', hye, hA', hg'⟩
    · have hy' : y = .bot := hy; subst hy'; rw [Shape.join_bot]; exact .inr ⟨n, A, g, hxe, hA, hg⟩
    cases hxe; cases hye
    refine .inr ⟨n, A, g ++ g', rfl, hA, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact hg e he
    · exact hg' e he

theorem join (O : CurriedIOut out Ts) {Δ : List VExpr} (hΔ : ⊢ Δ) {Rs p xs} {a b : TShape}
    (hxs : ∀ x ∈ xs, x.WF Δ) (hc : a.Compat Δ b) (hwa : a.WF Δ) (hwb : b.WF Δ)
    (ha : CurriedI out Δ p xs Rs a) (hb : CurriedI out Δ p xs Rs b) :
    CurriedI out Δ p xs Rs (a.join b) :=
  join_at O hΔ hxs ((TShape.Compat.def (Nat.le_max_left ..) (Nat.le_max_right ..)).1 hc)
    ((TShape.WF.def (Nat.le_max_left ..)).1 hwa) ((TShape.WF.def (Nat.le_max_right ..)).1 hwb)
    (CurriedI.lift O hΔ hxs (Nat.le_max_left ..) hwa ha)
    (CurriedI.lift O hΔ hxs (Nat.le_max_right ..) hwb hb)

/-- **Two curried shapes at related arguments and compatible inputs are compatible**, at any
common level. -/
theorem compat_at (O : CurriedIOut out Ts) (Oc : CurriedICompat out Ts) (hTs : ⊢ Ts.reverse) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {Δ p p' xs xs' n} {x y : Shape n}, ⊢ Δ →
      ArgsEq Δ Q p p' → List.Forall₂ (TShape.Compat Δ) xs xs' → (∀ z ∈ xs, z.WF Δ) →
      (∀ z ∈ xs', z.WF Δ) → x.WF Δ → y.WF Δ →
      CurriedI out Δ p xs Rs x.T → CurriedI out Δ p' xs' Rs y.T → x.Compat Δ y
  | [], Q, hQ, _, _, _, _, _, _, _, _, hΔ, hp, hxs, hw, hw', _, _, hx, hy => by
    simp only [List.append_nil] at hQ; subst hQ; exact Oc hΔ hp hxs hw hw' hx hy
  | R :: Rs, Q, hQ, Δ, p, p', xs, xs', _, x, y, hΔ, hp, hxs, hw, hw', hwx, hwy, hx, hy => by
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
    have ⟨_, _, hie, hoe⟩ := hwx.2.2.1.1 e he
    have ⟨_, _, hie', hoe'⟩ := hwy.2.2.1.1 e' he'
    have hwl {zs : List TShape} {z : TShape} (hz : ∀ w ∈ zs, w.WF Δ) (hzw : z.WF Δ) :
        ∀ w ∈ (zs ++ [z]).map (·.subst τ), w.WF Θ := by
      intro w hw
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
      rcases List.mem_append.1 hw₀ with h | h
      · exact (hz w₀ h).subst hΘ V
      · cases List.mem_singleton.1 h; exact hzw.subst hΘ V
    exact compat_at O Oc hTs Rs (Q ++ [R]) (by simp [← hQ]) hΘ hp' hxs'
      (hwl hw (TShape.WF.T.2 hie)) (hwl hw' (TShape.WF.T.2 hie')) (hoe.subst hΘ V) (hoe'.subst hΘ V)
      (CurriedI.subst O hΘ V (hg e he)) (CurriedI.subst O hΘ V (hg' e' he'))

theorem compat (O : CurriedIOut out Ts) (Oc : CurriedICompat out Ts) (hTs : ⊢ Ts.reverse)
    {Rs Q : List VExpr}
    (hQ : Q ++ Rs = Ts) {Δ p p' xs xs'} {a b : TShape} (hΔ : ⊢ Δ) (hp : ArgsEq Δ Q p p')
    (hxs : List.Forall₂ (TShape.Compat Δ) xs xs') (hxw : ∀ x ∈ xs, x.WF Δ)
    (hxw' : ∀ x ∈ xs', x.WF Δ) (hwa : a.WF Δ) (hwb : b.WF Δ)
    (ha : CurriedI out Δ p xs Rs a) (hb : CurriedI out Δ p' xs' Rs b) : a.Compat Δ b :=
  (TShape.Compat.def (Nat.le_max_left ..) (Nat.le_max_right ..)).2 <|
    compat_at O Oc hTs Rs Q hQ hΔ hp hxs hxw hxw' ((TShape.WF.def (Nat.le_max_left ..)).1 hwa)
      ((TShape.WF.def (Nat.le_max_right ..)).1 hwb)
      (CurriedI.lift O hΔ hxw (Nat.le_max_left ..) hwa ha)
      (CurriedI.lift O hΔ hxw' (Nat.le_max_right ..) hwb hb)

/-- **The arguments move along a definitional equality.** -/
theorem congr (O : CurriedIOut out Ts) (hTs : ⊢ Ts.reverse) :
    ∀ (Rs Q : List VExpr), Q ++ Rs = Ts → ∀ {Δ p p' xs} {m : TShape}, ⊢ Δ → ArgsEq Δ Q p p' →
      m.WF Δ → CurriedI out Δ p xs Rs m → CurriedI out Δ p' xs Rs m
  | [], Q, hQ, _, _, _, _, _, hΔ, hp, _, h => by
    simp only [List.append_nil] at hQ; subst hQ; exact O.congr hΔ hp h
  | R :: Rs, Q, hQ, Δ, p, p', xs, m, hΔ, hp, hw, h => by
    rcases h with h | ⟨n, A, g, rfl, hA, hg⟩
    · exact .inl h
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hRR : TyEq Δ (R.subst (Subst.dflt.consList p)) (R.subst (Subst.dflt.consList p')) :=
      .step (hR.Lsubst' hΔ hp.2.2)
    refine .inr ⟨n, A, g, rfl, hA.trans hRR, fun e he => ?_⟩
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    exact congr O hTs Rs (Q ++ [R]) (by simp [← hQ]) hΔ (hp.snoc hR (hA.defeqDF htm))
      (m := e.out.T) hout (hg e he)

/-- **A lookup in a curried graph** at a typed argument and an input is below a curried shape at
the arguments and inputs extended by them. -/
theorem eval (O : CurriedIOut out Ts) (Oc : CurriedICompat out Ts) (hTs : ⊢ Ts.reverse)
    {R : VExpr} {Rs Q : List VExpr}
    (hQ : Q ++ R :: Rs = Ts) {Δ p : List VExpr} {xs : List TShape} {n} {A : VExpr}
    {g : ShapeFun n} (hΔ : ⊢ Δ) (hp : ArgsEq Δ Q p p) (hxs : ∀ x ∈ xs, x.WF Δ)
    (hw : (Shape.lam A g : Shape (n+1)).WF Δ)
    (hc : CurriedI out Δ p xs (R :: Rs) (Shape.T (n := n+1) (.lam A g))) {q : VExpr}
    {x y : TShape} (hx : x.WF Δ) (hq : Δ ⊢ q : R.subst (Subst.dflt.consList p))
    (h : TEvaluates Δ g A q x y) :
    ∃ c, c.WF Δ ∧ CurriedI out Δ (p ++ [q]) (xs ++ [x]) Rs c ∧ y.LE Δ c := by
  rcases hc with hc | ⟨n', A', g', he, hA, hg⟩
  · cases hc
  cases he
  obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
  have hQ' : (Q ++ [R]) ++ Rs = Ts := by simp [← hQ]
  have hpq : ArgsEq Δ (Q ++ [R]) (p ++ [q]) (p ++ [q]) := hp.snoc hR hq
  have hxs' : ∀ z ∈ xs ++ [x], z.WF Δ := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact hxs z hz
    · cases List.mem_singleton.1 hz; exact hx
  have hrefl : List.Forall₂ (TShape.LE Δ) xs xs := Forall₂.of_refl fun z hz => .refl (hxs z hz)
  induction h with
  | bot => exact ⟨_, TShape.WF.bot, bot O, .refl TShape.WF.bot⟩
  | entry e he hlab hin =>
    have ⟨_, htm, _, hout⟩ := hw.2.2.1.1 e he
    refine ⟨e.out.T, hout, ?_, .refl hout⟩
    have h1 := congr O hTs Rs (Q ++ [R]) hQ' hΔ (hp.snoc hR (hA.defeqDF hlab.2)) (m := e.out.T)
      hout (hg e he)
    exact inp_mono O hΔ (Forall₂.append_single hrefl hin) hout h1
  | lower hle _ ih =>
    obtain ⟨c, hwc, hc, hle'⟩ := ih
    exact ⟨c, hwc, hc, hle.trans hΔ hle'⟩
  | join _ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hw₁, hc₁, hle₁⟩ := ih₁
    obtain ⟨c₂, hw₂, hc₂, hle₂⟩ := ih₂
    have hcx : List.Forall₂ (TShape.Compat Δ) (xs ++ [x]) (xs ++ [x]) :=
      Forall₂.of_refl fun z hz => (TShape.Compat.of_common_upper hΔ (hxs' z hz)
        (.refl (hxs' z hz)) (.refl (hxs' z hz)))
    have hcc := compat O Oc hTs hQ' hΔ hpq hcx hxs' hxs' hw₁ hw₂ hc₁ hc₂
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hw₁ hw₂ hcc
    exact ⟨_, hw₁.join hΔ hcc hw₂, join O hΔ hxs' hcc hw₁ hw₂ hc₁ hc₂,
      TShape.join_le hΔ (hle₁.trans hΔ hl₁) (hle₂.trans hΔ hl₂)⟩

end CurriedI

end Lean4Lean.Labelled

/-! ## The constructor's family -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- Below a constructor shape is `⊥`, or a constructor shape at equal labels whose fields are
below. -/
theorem TShape.le_ctor {Δ : List VExpr} (hΔ : ⊢ Δ) {m : TShape} {k} {cn : Name}
    {ls : List VLevel} {ps fl : List VExpr} {fv : List (Shape k)}
    (h : m.LE Δ (Shape.T (n := k+1) (.ctor cn ls ps fl fv))) :
    m.2 = .bot ∨ ∃ j ls' ps' fl' fv', m = Shape.T (n := j+1) (.ctor cn ls' ps' fl' fv') ∧
      CtorLabelEq Δ cn ls' ps' fl' cn ls ps fl ∧
      List.Forall₂ (fun a b => TShape.LE Δ a.T b.T) fv' fv := by
  obtain ⟨n, x⟩ := m
  obtain ⟨M, hkM, hnM, h2⟩ := TShape.LE.at_succ (s := x) h
  cases n with
  | zero => cases x with | bot => exact .inl rfl | sort => cases h2
  | succ n =>
    cases x with
    | bot => exact .inl rfl
    | ctor cn' ls' ps' fl' fv' =>
      have hl : CtorLabelEq Δ cn' ls' ps' fl' cn ls ps fl := h2.1
      cases hl.1
      refine .inr ⟨n, ls', ps', fl', fv', rfl, hl, Forall₂.imp (Forall₂.map_iff.1 h2.2.1)
        fun a _ b _ hab => ?_⟩
      exact (TShape.LE.def hΔ (Nat.le_of_succ_le_succ hnM) hkM).2 hab
    | _ => cases h2

/-- A constructor shape at the arguments `p`, whose fields are below the field inputs: what a
saturated constructor application offers, or `⊥`, and only `⊥` when the instance is a
proposition. -/
def ctorOut (cn : Name) (ls : List VLevel) (np : Nat) (rel : Bool)
    (Δ p : List VExpr) (xs : List TShape) (m : TShape) : Prop :=
  m.2 = .bot ∨ rel = true ∧ ∃ k ls' ps fl fv, m = Shape.T (n := k+1) (.ctor cn ls' ps fl fv) ∧
    CtorLabelEq Δ cn ls' ps fl cn ls (p.take np) (p.drop np) ∧
    (∀ x ∈ fv, x.WF Δ) ∧ List.Forall₂ (fun x y => TShape.LE Δ x.T y) fv (xs.drop np)

theorem CtorSpec.argsEq {cn d t T c} (hc : CtorSpec cn d t T c) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) {Δ p p'}
    (h : ArgsEq Δ (ctorArgTys d c ls) p p') :
    CtorLabelEq Δ cn ls (p.take d.params.length) (p.drop d.params.length) cn ls
      (p'.take d.params.length) (p'.drop d.params.length) := by
  have h1 := h.1; have h2 := h.2.1
  simp only [length_ctorArgTys] at h1 h2
  refine ⟨rfl, forall₂_equiv_refl ls, d, t, T, c, hc, hls, hls, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · rw [List.take_append_drop, List.take_append_drop]; exact h.2.2

theorem CtorSpec.curriedOut {cn d t T c} (hc : CtorSpec cn d t T c) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) (rel : Bool) :
    CurriedIOut (ctorOut cn ls d.params.length rel) (ctorArgTys d c ls) where
  bot := .inl (by cases ‹Nat› <;> rfl)
  mono {Δ p xs m m'} hΔ hle h := by
    rcases h with hb | ⟨hr, k, ls', ps, fl, fv, rfl, hl, hw, hf⟩
    · exact .inl (TShape.le_bot hΔ hb hle)
    rcases TShape.le_ctor hΔ hle with hb | ⟨j, ls'', ps', fl', fv', rfl, hl', hf'⟩
    · exact .inl hb
    have hw' := hle.wf
    exact .inr ⟨hr, j, ls'', ps', fl', fv', rfl, hl'.trans hΔ hl, hw'.2.2.1,
      Forall₂.comp hf' hf fun _ _ _ a b => a.trans hΔ b⟩
  lift {Δ p xs m K} hΔ hK hwm h := by
    rcases h with hb | ⟨hr, k, ls', ps, fl, fv, rfl, hl, hw, hf⟩
    · exact .inl (show Shape.lift K m.2 = .bot by rw [hb]; exact Shape.lift_bot)
    cases K with
    | zero => exact .inl rfl
    | succ K =>
      have hk : k ≤ K := Nat.le_of_succ_le_succ hK
      refine .inr ⟨hr, K, ls', ps, fl, fv.map (Shape.lift K), rfl, hl, fun x hx => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (Shape.lift_wf hk).2 (hw y hy)
      · refine Forall₂.map_left_iff.2 (Forall₂.imp hf fun a ha _ _ hab => ?_)
        exact (TShape.lift_le_self hΔ hk (hw a ha)).trans hΔ hab
  join {Δ p xs n x y} hΔ _ hc hwx hwy hx hy := by
    rcases hx with hb | ⟨hr, k, ls', ps, fl, fv, hxe, hl, hw, hf⟩
    · have : x = .bot := hb; subst this; rwa [Shape.bot_join]
    rcases hy with hb | ⟨-, k', ls'', ps', fl', fv', hye, -, hw', hf'⟩
    · have : y = .bot := hb; subst this; rw [Shape.join_bot]
      exact .inr ⟨hr, k, ls', ps, fl, fv, hxe, hl, hw, hf⟩
    cases hxe; cases hye
    refine .inr ⟨hr, k, ls', ps, fl, List.zipWith Shape.join fv fv', rfl, hl,
      Forall₂.mem_zipWith hc.2 fun a ha b hb hab => Shape.WF.join hΔ hab (hw a ha) (hw' b hb), ?_⟩
    exact Forall₂.zipWith_left hf hf' fun a b z ha hb => TShape.join_T ▸ TShape.join_le hΔ ha hb
  subst {Δ Θ τ p xs m} hΘ V h := by
    rcases h with hb | ⟨hr, k, ls', ps, fl, fv, rfl, hl, hw, hf⟩
    · exact .inl (show Shape.subst m.2 τ = .bot by rw [hb]; exact Shape.subst_bot)
    refine .inr ⟨hr, k, ls', _, _, fv.map (Shape.subst · τ), rfl, ?_, fun x hx => ?_, ?_⟩
    · have := hl.subst hΘ V; rwa [List.map_take, List.map_drop] at this
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hw y hy).subst hΘ V
    · rw [← List.map_drop]
      exact Forall₂.map_iff.2 (Forall₂.imp hf fun _ _ _ _ hab => hab.subst hΘ V)
  congr {Δ p p' xs m} hΔ hp h := by
    rcases h with hb | ⟨hr, k, ls', ps, fl, fv, rfl, hl, hw, hf⟩
    · exact .inl hb
    exact .inr ⟨hr, k, ls', ps, fl, fv, rfl, hl.trans hΔ (hc.argsEq hls hlen hp), hw, hf⟩
  inp {Δ p xs xs' m} hΔ hx h := by
    rcases h with hb | ⟨hr, k, ls', ps, fl, fv, rfl, hl, hw, hf⟩
    · exact .inl hb
    exact .inr ⟨hr, k, ls', ps, fl, fv, rfl, hl, hw,
      Forall₂.comp hf (Forall₂.drop _ hx) fun _ _ _ a b => a.trans hΔ b⟩


theorem CtorSpec.curriedOut_compat {cn d t T c} (hc : CtorSpec cn d t T c) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) (rel : Bool) :
    CurriedICompat (ctorOut cn ls d.params.length rel) (ctorArgTys d c ls) := by
  intro Δ p p' xs xs' n x y hΔ hp hxs _ _ hx hy
  rcases hx with hb | ⟨-, k, ls', ps, fl, fv, hxe, hl, hw, hf⟩
  · have : x = .bot := hb; subst this; exact .bot_left
  rcases hy with hb | ⟨-, k', ls'', ps', fl', fv', hye, hl', hw', hf'⟩
  · have : y = .bot := hb; subst this; exact .bot_right
  cases hxe; cases hye
  refine ⟨hl.trans hΔ ((hc.argsEq hls hlen hp).trans hΔ (hl'.symm hΔ)), ?_⟩
  refine Forall₂.three hf hf' (Forall₂.drop _ hxs) fun a b z w ha hb hzw => ?_
  exact TShape.Compat.T.1 (((hzw.anti_right hΔ hb).symm hΔ).anti_right hΔ ha |>.symm hΔ)

end Lean4Lean.Labelled
