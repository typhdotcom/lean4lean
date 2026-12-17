import Lean4Lean.Theory.Typing.Labelled.Shape

/-! # Typing of labelled shapes

`TShape.HasType Δ m a` says the shape `m` is a well-typed inhabitant of
the type-shape `a`.  It is one inductive over `TShape`, the shapes at all
levels; see the section heading below it for why.

It is built on two graph lookups: `ShapeFun.Eval` (`Shape.lean`), the
relational lookup at a fixed level (`popl27`'s `ShapeFun.app` was a
function, correct only because graphs were saturated; saturation is gone,
so the codomain type comes from a relation, which is also how the other
repo reads it — `rawExtend T X` quantifies `∃ c ∈ T`), and `TEvaluates`,
just below, the same lookup over `TShape`, which is where all the level
bookkeeping happens once.

Together with `SoundTy` this plays the role of intgrah's decoder.  Its
fixed-point construction
(`piStep`/`piStage`/`rank`/`piLimit`) is unnecessary here because the
recursion is structural in the level. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

variable {Δ : List VExpr}

/-! ## Codes and cumulativity

There is no separate `IsCode` predicate: a shape is a code exactly when it
is a type, `HasType Δ a .type`.  Typing at a sort shape reads only
`Univ.rel`, whether the sort is outside `Prop`, so every non-`Prop` sort
types the same shapes, and `Prop` is **cumulative in the model** below
them — a proof-irrelevant former is also a proof-relevant type.
Cumulativity is `HasType.cumul`.

(intgrah does keep a separate `IsCode`, because it has no typing
relation on shapes at all and needs a downward-closed predicate for its
universe retraction.  With `HasType` available, `popl27`'s route is the
right one: the lemma that replaces downward closure is `mono_r`, which
carries the hypothesis that the *larger* type is itself a type, and so
never needs `HasType · (sort r)` to be downward closed.) -/

/-! ## The lookup is coherent

What the relational lookup owes and `popl27` does not: `popl27`'s lookup is a
saturated max-below *function*, single-valued, so there is nothing to
join and nothing to check. -/

/-! ## Why typing is not indexed by the level

Typing by recursion on the level has to be transported along `lift`, and
the reflection direction of that transport dictates the clauses: to
reflect, the `lam` clause must be stated per entry, and per entry it is
not closed under the order, whose lookup has joins.  A dominating codomain restores closure and
destroys reflection.  The inductive over `TShape` has neither problem,
and the tension recurs wherever a clause quantifies over a witness at a
level of its own.

Reflection of the order along `lift` comes from `ShapeFun.Eval.lift_of`
alone, which the lookup's `join` side condition pays for. -/

/-! ## Typing over `TShape`, as one inductive

Defined directly on `TShape` there is nothing to reflect, and every clause
**pins the shape of its subject and its type** while leaving the
*contents* free.  A λ below `.lam A₀ g` is the `lam` clause again at its
own graph, with `g₀` kept as the generator the codomain witnesses live over
(the other repo's pattern — *the conditions constrain a generator above the
shape being classified*, `ΩLower`, `piGenerator`).  Everything strictly below a shape and not of its head is `⊥`, and the
`bot` clause takes that.  `mono_l` and `mono_r` are then both theorems.

`forallE` is stated *directly* on `d` and `f`, with no
generator: `mono_l` pushes the premises into a smaller Π through
`Eval.tHasType`, whose `join` case is `join_sort` and whose `lower` case
is `mono_l_sort` — available because a Π is typed at a sort, where no
existential level can appear.

`lam` and `forallE` pay for pinning with a `Shape.WF` premise, since their
subject's well-formedness is not otherwise free.

The codomain witness of `lam` is a **list of pairs** `g₀`, not an `∃`
inside the premise: `∃ c, … ∧ HasType …` would put the inductive under
`Exists`, and the kernel refuses a nested inductive whose parameters
mention locals (here `Shape n'` mentions `n'`).  A *function*
`Entry (Shape n₀) → TShape` typechecks but does not substitute — see
`HasType.subst`.  For the same reason the constructors spell the Π
condition out rather than abbreviating it: the kernel will not take the
inductive being declared as an argument to a definition. -/

/-- The order carries the well-formedness of its lower bound at the total
level too, which is `Shape.LE.wf` through the canonical level. -/
nonrec theorem TShape.LE.wf {Δ : List VExpr} {a b : TShape} (h : a.LE Δ b) :
    a.WF Δ :=
  (Shape.lift_wf (Nat.le_max_left ..)).1 h.wf

/-- `⊥` is well formed at every level. -/
theorem Shape.WF.bot {Δ : List VExpr} {n} :
    (.bot : Shape n).WF Δ := by cases n <;> trivial

/-- A sort is well formed at every level. -/
theorem Shape.WF.sort {Δ : List VExpr} {n} {r : Univ} :
    (.sort r : Shape n).WF Δ := by cases n <;> trivial

/-- Only a sort is above a sort. -/
theorem Shape.sort_le {Δ : List VExpr} {n} {s : Shape n} {r : Univ}
    (h : (sort r).LE Δ s) : s = .sort r := by
  cases n with
  | zero => cases s with | bot => cases h | sort r' => cases h; rfl
  | succ n => cases s <;> cases h; rfl

/-- A sort is rigid: anything above it is it, at whatever level.  Proved by
reflecting the comparison back down with `Shape.lift_le_lift`. -/
theorem TShape.LE.sort_eq {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {j : Univ} {a : TShape}
    (h : (Shape.T (n := n) (.sort j)).LE Δ a) : a.2 = .sort j := by
  have h2 : ((.sort j : Shape n).lift (max n a.1)).LE Δ
      (a.2.lift (max n a.1)) := h
  rw [Shape.lift_sort,
    show (Shape.sort j : Shape (max n a.1)) = (Shape.sort j : Shape a.1).lift (max n a.1) from
      Shape.lift_sort.symm] at h2
  exact Shape.sort_le ((Shape.lift_le_lift hΔ (Nat.le_max_right ..)).1 h2)

/-- Inversion for a bound against a shape at a positive level, with the
level arithmetic done once: the comparison can be read at a successor
level, where `Shape.LE` computes. -/
theorem TShape.LE.at_succ {Δ : List VExpr} {n} {t : Shape (n+1)} {j} {s : Shape j}
    (h : LE Δ (Shape.T s) (Shape.T t)) :
    ∃ M, n ≤ M ∧ j ≤ M + 1 ∧ (s.lift (M+1)).LE Δ (t.lift (M+1)) := by
  obtain ⟨M, hM⟩ : ∃ M, max j (n+1) = M+1 := by
    cases hmax : max j (n+1) with
    | zero => exact absurd (hmax ▸ j.le_max_right (n+1)) (by omega)
    | succ M => exact ⟨M, rfl⟩
  have hn : n + 1 ≤ M + 1 := hM ▸ j.le_max_right (n+1)
  have hj : j ≤ M + 1 := hM ▸ j.le_max_left (n+1)
  refine ⟨M, Nat.le_of_succ_le_succ hn, hj, ?_⟩
  have h2 : (s.lift (max j (n+1))).LE Δ (t.lift (max j (n+1))) := h
  rwa [hM] at h2

/-- The same, when it is the *smaller* shape that sits at a positive level.
Needed for `sort`, whose generator may sit at level `0`. -/
theorem TShape.LE.src_succ {Δ : List VExpr} {n} {t : Shape n} {j} {s : Shape (j+1)}
    (h : LE Δ (Shape.T s) (Shape.T t)) :
    ∃ M, j ≤ M ∧ n ≤ M + 1 ∧ (s.lift (M+1)).LE Δ (t.lift (M+1)) := by
  obtain ⟨M, hM⟩ : ∃ M, max (j+1) n = M+1 := by
    cases hmax : max (j+1) n with
    | zero => exact absurd (hmax ▸ (j+1).le_max_left n) (by omega)
    | succ M => exact ⟨M, rfl⟩
  have hj : j + 1 ≤ M + 1 := hM ▸ (j+1).le_max_left n
  have hn : n ≤ M + 1 := hM ▸ (j+1).le_max_right n
  refine ⟨M, Nat.le_of_succ_le_succ hj, hn, ?_⟩
  have h2 : (s.lift (max (j+1) n)).LE Δ (t.lift (max (j+1) n)) := h
  rwa [hM] at h2

/-- The lookup over `TShape`: the four rules of `ShapeFun.Eval`, comparing
with the level-independent `TShape.LE`, so it needs no `lift` lemma. -/
inductive TEvaluates (Δ : List VExpr) {n} (f : ShapeFun n) (A a : VExpr) (x : TShape) :
    TShape → Prop where
  | bot : TEvaluates Δ f A a x TShape.bot
  | entry (e : Entry (Shape n)) : e ∈ f → LabelEq Δ A e.tm A a →
    TShape.LE Δ e.inp.T x → TEvaluates Δ f A a x e.out.T
  | lower {y z} : TShape.LE Δ y z → TEvaluates Δ f A a x z → TEvaluates Δ f A a x y
  | join {y z} : TShape.Compat Δ y z → TEvaluates Δ f A a x y → TEvaluates Δ f A a x z →
    TEvaluates Δ f A a x (y.join z)

/-- Everything the lookup returns is well formed, given that the graph's
outputs are.  `bot` and `join` are the join semilattice, `entry` is the
hypothesis, and `lower` is free: the order carries the well-formedness of
its lower bound.  This is why `lam` needs no `WF` premise on its codomain
witnesses. -/
theorem TEvaluates.wf {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n} {A a : VExpr}
    {x : TShape} (hf : ∀ e ∈ f, e.out.T.WF Δ)
    {c : TShape} (h : TEvaluates Δ f A a x c) : c.WF Δ := by
  induction h with
  | bot => exact .bot
  | entry e he => exact hf e he
  | lower hle => exact hle.wf
  | join hc _ _ ih₁ ih₂ => exact ih₁.join hΔ hc ih₂

/-- The lookup grows when the input grows.  Only `entry` has content. -/
theorem TEvaluates.mono_inp {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n} {A a : VExpr}
    {x x' : TShape} (hx : x.LE Δ x')
    {c : TShape} (h : TEvaluates Δ f A a x c) : TEvaluates Δ f A a x' c := by
  induction h with
  | bot => exact .bot
  | entry e he hl hin => exact .entry e he hl (hin.trans hΔ hx)
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- The lookup grows when the label moves along a definitional equality and
the input grows. -/
theorem TEvaluates.mono {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n} {A a A' a' : VExpr}
    {x x' : TShape} (hlab : LabelEq Δ A a A' a') (hx : x.LE Δ x')
    {c : TShape} (h : TEvaluates Δ f A a x c) : TEvaluates Δ f A' a' x' c := by
  induction h with
  | bot => exact .bot
  | entry e he hl hin => exact .entry e he (hl.trans hlab).right (hin.trans hΔ hx)
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- **The query's type moves freely along a definitional equality.**

Only the type: retyping converts the label equation `entry` carries along
the equality of types, which needs no typing of the query's term.  This is
what lets two `app` derivations at the same argument but different domain
labels be read at one query, without the argument having to be typed,
which at a non-admissible valuation it is not. -/
theorem TEvaluates.retype {Δ : List VExpr} {n} {f : ShapeFun n} {A A' a : VExpr}
    {x : TShape} (hA : TyEq Δ A A')
    {c : TShape} (h : TEvaluates Δ f A a x c) : TEvaluates Δ f A' a x c := by
  induction h with
  | bot => exact .bot
  | entry e he hl hin => exact .entry e he (hl.retype hA) hin
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- Two lookups at one query in one coherent graph are compatible, so
their join exists.  `ShapeFun.Eval.compat` at the total level, with the same
double induction. -/
theorem TEvaluates.compat {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n} {A a : VExpr}
    {x : TShape} (hf : f.Compat Shape.Compat Δ A f) (hwx : x.WF Δ)
    {y z : TShape} (hy : TEvaluates Δ f A a x y) (hz : TEvaluates Δ f A a x z) :
    y.Compat Δ z := by
  induction hy with
  | bot => exact .bot_left
  | lower hle _ ih => exact (ih.symm hΔ).anti_right hΔ hle |>.symm hΔ
  | join _ _ _ ih₁ ih₂ => exact ih₁.join hΔ ih₂
  | entry e he hlab hin
  induction hz with
  | bot => exact TShape.Compat.bot_right
  | entry e' he' hlab' hin' =>
    refine (TShape.Compat.T (n := n)).2 ?_
    have := hf e he e' he' Δ .id hΔ (.id hΔ) ?_ ?_
    · simpa using this
    · simpa using hlab.trans hlab'.symm
    have := TShape.Compat.of_common_upper hΔ hwx hin hin'
    simpa using (TShape.Compat.T (n := n)).1 this
  | lower hle _ ih => exact ih.anti_right hΔ hle
  | join _ _ _ ih₁ ih₂ => exact ((ih₁.symm hΔ).join hΔ (ih₂.symm hΔ)).symm hΔ

/-- A lookup in a covered graph is a lookup in the covering one. -/
theorem TEvaluates.trans {Δ : List VExpr} (hΔ : ⊢ Δ) {n n'} {f : ShapeFun n} {f' : ShapeFun n'}
    {A a : VExpr} {x : TShape}
    (hf : ∀ e ∈ f, TEvaluates Δ f' A e.tm e.inp.T e.out.T)
    {c : TShape} (h : TEvaluates Δ f A a x c) : TEvaluates Δ f' A a x c := by
  induction h with
  | bot => exact .bot
  | entry e he hl hin => exact (hf e he).mono hΔ hl hin
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- A lookup survives lifting the graph: the lifted entry has the same
label, an input equivalent to the old one and an output equivalent to the
old one, so `mono_inp` and `lower` carry it across. -/
theorem TEvaluates.lift_graph {Δ : List VExpr} (hΔ : ⊢ Δ) {n m} (hm : n ≤ m)
    {f : ShapeFun n} (hw : f.WFE (Shape.WF Δ)) {A a : VExpr} {x : TShape}
    {c : TShape} (h : TEvaluates Δ f A a x c) :
    TEvaluates Δ (ShapeFun.lift (Shape.lift m) f) A a x c := by
  induction h with
  | bot => exact .bot
  | entry e he hl hin =>
    have hwe := hw e he
    refine .lower (TShape.LE.le_lift hΔ (m := e.out.T) hm hwe.2) ?_
    refine .entry _ (ShapeFun.mem_lift.2 ⟨e, he, rfl⟩) hl ?_
    exact (TShape.LE.lift_le hΔ (m := e.inp.T) hm hwe.1).trans hΔ hin
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- A lookup survives adding entries to the graph: only `entry` has
content, and there it is membership. -/
theorem TEvaluates.mono_graph {Δ : List VExpr} {n} {f f' : ShapeFun n} {A a : VExpr}
    {x : TShape} (hf : ∀ e ∈ f, e ∈ f')
    {c : TShape} (h : TEvaluates Δ f A a x c) : TEvaluates Δ f' A a x c := by
  induction h with
  | bot => exact .bot
  | entry e he hl hin => exact .entry e (hf e he) hl hin
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- The level-indexed lookup is the `TShape` one, at a fixed level.  Only
`bot` and `join` need anything: `TEvaluates.bot` lands at `⟨0, ⊥⟩` where the
goal is at `⟨n, ⊥⟩`, and `TShape.join` sits at `max n n`. -/
theorem ShapeFun.Eval.toT {Δ : List VExpr} {n} {f : ShapeFun n} {A a : VExpr}
    {x y : Shape n} (h : f.Eval Δ (Shape.LE Δ) A a x y) :
    TEvaluates Δ f A a x.T y.T := by
  induction h with
  | bot => exact .lower (TShape.bot_le' rfl) .bot
  | entry e he hl hin => exact .entry e he hl (TShape.LE.T.2 hin)
  | lower hle _ ih => exact .lower (TShape.LE.T.2 hle) ih
  | join hc hy hz ih₁ ih₂ =>
    -- `TEvaluates.join` lands at `TShape.join y.T z.T`, whose level is
    -- `max n n`, where the goal's is `n`; `TShape.join_T` is that dependent
    -- rewrite along `Nat.max_self`
    exact TShape.join_T ▸ .join (TShape.Compat.T.2 hc) ih₁ ih₂

/-- A graph covers itself: each entry is its own lookup.  The label and
input reflexivities are exactly what `ShapeFun.WF` supplies. -/
theorem TEvaluates.refl {Δ : List VExpr} {n} {f : ShapeFun n}
    (hw : f.WF Δ Ty oB (@Shape.WF _ Δ _)) :
    ∀ e ∈ f, TEvaluates Δ f Ty e.tm e.inp.T e.out.T := by
  intro e he
  obtain ⟨hty, htm, hin, _⟩ := hw.1 e he
  exact .entry e he ⟨hty, htm⟩ (TShape.LE.T.2 (.refl hin))

/-- Entrywise coverage survives lifting the covered graph: `lift` moves
neither an input nor an output, as a `TShape`.  Used where a clause's graph
is compared at a level above both. -/
theorem TEvaluates.lift_cover {Δ : List VExpr} (hΔ : ⊢ Δ) {n n'} {g : ShapeFun n}
    {f' : ShapeFun n'} {k} (hk : n ≤ k) (hw : g.WF Δ Ty oB (@Shape.WF _ Δ _))
    (hg : ∀ e ∈ g, TEvaluates Δ f' Ty e.tm e.inp.T e.out.T) :
    ∀ e ∈ ShapeFun.lift (Shape.lift k) g,
      TEvaluates Δ f' Ty e.tm e.inp.T e.out.T := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_lift.1 he
  have hwe := hw.1 e₀ he₀
  refine .lower (TShape.LE.lift_le hΔ (m := e₀.out.T) hk hwe.2.2.2.forget) ?_
  exact (hg e₀ he₀).mono_inp hΔ (TShape.LE.le_lift hΔ (m := e₀.inp.T) hk hwe.2.2.1)

/-- And back: coverage of the lift is coverage of the graph. -/
theorem TEvaluates.lower_cover {Δ : List VExpr} (hΔ : ⊢ Δ) {n n'} {g : ShapeFun n}
    {f' : ShapeFun n'} {k} (hk : n ≤ k) (hw : g.WF Δ Ty oB (@Shape.WF _ Δ _))
    (hg : ∀ e ∈ ShapeFun.lift (Shape.lift k) g,
      TEvaluates Δ f' Ty e.tm e.inp.T e.out.T) :
    ∀ e ∈ g, TEvaluates Δ f' Ty e.tm e.inp.T e.out.T := by
  intro e he
  have hwe := hw.1 e he
  refine .lower (TShape.LE.le_lift hΔ (m := e.out.T) hk hwe.2.2.2.forget) ?_
  refine .mono_inp hΔ (TShape.LE.lift_le hΔ (m := e.inp.T) hk hwe.2.2.1) ?_
  exact hg _ (ShapeFun.mem_lift.2 ⟨e, he, rfl⟩)

/-- The converse transport: a graph `g'` whose *lift* is covered by `g`,
which is itself covered by `f'`, is covered by `f'` at its own level.  This
is what a `Shape.LE` between two λ-shapes, read at a level above both,
hands back to the `lam` clause. -/
theorem TEvaluates.of_cover_lift {Δ : List VExpr} (hΔ : ⊢ Δ) {j k n'} (hjk : j ≤ k)
    {g' : ShapeFun j} {g : ShapeFun k} {f' : ShapeFun n'}
    (hw : g'.WF Δ Ty oB (@Shape.WF _ Δ _))
    (hcov : ∀ e ∈ ShapeFun.lift (Shape.lift k) g',
      g.Eval Δ (Shape.LE Δ) Ty e.tm e.inp e.out)
    (hg : ∀ e ∈ g, TEvaluates Δ f' Ty e.tm e.inp.T e.out.T) :
    ∀ e ∈ g', TEvaluates Δ f' Ty e.tm e.inp.T e.out.T := by
  intro e he
  have hwe := hw.1 e he
  have h2 := trans hΔ hg (hcov _ (ShapeFun.mem_lift.2 ⟨e, he, rfl⟩)).toT
  exact .lower (TShape.LE.le_lift hΔ (m := e.out.T) hjk hwe.2.2.2.forget)
    (h2.mono_inp hΔ (TShape.LE.lift_le hΔ (m := e.inp.T) hjk hwe.2.2.1))

/-! ### The `_decomp` family

`popl27`'s component inversions for the order, in the form these clauses
consume them: the sub-shape relations come back as `TShape.LE` **at their
own canonical levels** rather than at `max n n'`, and a graph relation
comes back as *coverage over `TShape`* — each entry of the smaller graph
is a lookup in whatever the bigger one's entries are lookups in.  The
level arithmetic is `TShape.LE.at_succ` once, here, instead of at every
use site. -/

/-- The domain half of `forallE_decomp`, which needs no well-formedness:
the Π order is covariant in the domain. -/
theorem TShape.LE.forallE_dom {Δ : List VExpr} (hΔ : ⊢ Δ) {n n'}
    {A B A' B' : VExpr} {d : Shape n} {f : ShapeFun n} {d' : Shape n'} {f' : ShapeFun n'}
    (h : (Shape.T (n := n+1) (.forallE A B d f)).LE Δ
      (Shape.T (n := n'+1) (.forallE A' B' d' f'))) :
    d.T.LE Δ d'.T := by
  obtain ⟨M, hn'M, hnM, h2⟩ := h.at_succ
  exact (TShape.LE.def hΔ (Nat.le_of_succ_le_succ hnM) hn'M).2 h2.2.1

/-- Π-decomposition.  The codomain half composes the coverage the order
gives with a coverage of the bigger graph, which is what both `mono_l` and
`mono_r` have to hand. -/
theorem TShape.LE.forallE_decomp {Δ : List VExpr} (hΔ : ⊢ Δ) {n n' k}
    {A B A' B' : VExpr} {d : Shape n} {f : ShapeFun n} {d' : Shape n'}
    {f' : ShapeFun n'} {f'' : ShapeFun k}
    (h : (Shape.T (n := n+1) (.forallE A B d f)).LE Δ
      (Shape.T (n := n'+1) (.forallE A' B' d' f')))
    (hw' : Shape.WF (n := n'+1) Δ (.forallE A' B' d' f'))
    (hf' : ∀ e ∈ f', TEvaluates Δ f'' A' e.tm e.inp.T e.out.T) :
    PiLabelEq Δ A B A' B' ∧ d.T.LE Δ d'.T ∧
      ∀ e ∈ f, TEvaluates Δ f'' A e.tm e.inp.T e.out.T := by
  have hw := h.wf
  obtain ⟨M, hn'M, hnM, h2⟩ := h.at_succ
  have hn : n ≤ M := Nat.le_of_succ_le_succ hnM
  have hA : TyEq Δ A' A := h2.1.1.symm
  refine ⟨h2.1, (LE.def hΔ hn hn'M).2 h2.2.1, .of_cover_lift hΔ hn hw.2.2.2.1 h2.2.2.1.1 ?_⟩
  exact .lift_cover hΔ hn'M (hw'.2.2.2.1.retype hA) fun e he => (hf' e he).retype hA

/-- λ-decomposition: a λ-shape's graph is covered by any bigger one's, and
the non-degeneracy conjuncts are about the smaller graph alone, so they
carry no information downwards. -/
theorem TShape.LE.lam_decomp {Δ : List VExpr} (hΔ : ⊢ Δ) {n n' k} {A A' : VExpr}
    {g : ShapeFun n} {g' : ShapeFun n'} {f'' : ShapeFun k}
    (h : (Shape.T (n := n+1) (.lam A g)).LE Δ (Shape.T (n := n'+1) (.lam A' g')))
    (hw' : Shape.WF (n := n'+1) Δ (.lam A' g'))
    (hg' : ∀ e ∈ g', TEvaluates Δ f'' A' e.tm e.inp.T e.out.T) :
    ∀ e ∈ g, TEvaluates Δ f'' A e.tm e.inp.T e.out.T := by
  have hw := h.wf
  obtain ⟨M, hn'M, hnM, h2⟩ := h.at_succ
  have hA : TyEq Δ A' A := h2.2.2.2.1.symm
  exact .of_cover_lift hΔ (Nat.le_of_succ_le_succ hnM) hw.2.2.1 h2.1.1
    (.lift_cover hΔ hn'M (hw'.2.2.1.retype hA) fun e he => (hg' e he).retype hA)

/-- The lookup only sees its query label up to definitional equality. -/
theorem TEvaluates.label {Δ : List VExpr} {n} {f : ShapeFun n} {A a A' a' : VExpr}
    {x c : TShape} (hlab : LabelEq Δ A a A' a') (H : TEvaluates Δ f A a x c) :
    TEvaluates Δ f A' a' x c := by
  induction H with
  | bot => exact .bot
  | entry e he hl hin => exact .entry e he (hl.trans hlab).right hin
  | lower hle _ ih => exact .lower hle ih
  | join hc _ _ ih₁ ih₂ => exact .join hc ih₁ ih₂

/-- The lookup transports along a typed substitution, rule by rule.  The
`join` case is the only one with content, and it is `TShape.join_subst`. -/
theorem TEvaluates.subst {Δ Θ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ)
    (W : SubstEq Θ τ τ Δ) {n} {f : ShapeFun n} {A a : VExpr} {x : TShape} :
    ∀ {c : TShape}, TEvaluates Δ f A a x c →
      TEvaluates Θ (f.subst (Shape.subst · τ) τ) (A.subst τ) (a.subst τ)
        (x.subst τ) (c.subst τ) := by
  intro c h
  induction h with
  | bot => exact .bot
  | entry e he hl hin =>
    exact .entry _ (ShapeFun.mem_subst.2 ⟨e, he, rfl⟩) (hl.subst hΘ W) (hin.subst hΘ W)
  | lower hle _ ih => exact .lower (hle.subst hΘ W) ih
  | join hc _ _ ih₁ ih₂ =>
    exact TShape.join_subst ▸ .join (hc.subst hΘ W) ih₁ ih₂

/-- Lifting a shape's level does not move it in the order: the `TShape`
it names is the same one. -/
theorem TShape.lift_le_self {Δ : List VExpr} (hΔ : ⊢ Δ) {n k} (h : n ≤ k) {x : Shape n}
    (hw : Shape.WF Δ x) : LE Δ (Shape.T (Shape.lift k x)) x.T := by
  refine (LE.def hΔ (k := max k n) (Nat.le_max_left ..) (Nat.le_max_right ..)).2 ?_
  rw [Shape.lift_lift h]
  exact .refl ((Shape.lift_wf (k.le_max_right n)).2 hw)

theorem TShape.self_le_lift {Δ : List VExpr} (hΔ : ⊢ Δ) {n k} (h : n ≤ k) {x : Shape n}
    (hw : Shape.WF Δ x) : LE Δ x.T (Shape.T (Shape.lift k x)) := by
  refine (LE.def hΔ (k := max k n) (Nat.le_max_right ..) (Nat.le_max_left ..)).2 ?_
  rw [Shape.lift_lift h]
  exact .refl ((Shape.lift_wf (k.le_max_right n)).2 hw)

/-- Typing, over `TShape`. -/
inductive TShape.HasType (Δ : List VExpr) : TShape → TShape → Prop where
  | bot : HasType Δ a TShape.type → HasType Δ (Shape.T (n := n) .bot) a
  | sort {j : Univ} : j.rel = true →
    HasType Δ (Shape.T (n := n) (.sort r)) (Shape.T (n := k) (.sort j))
  -- stated directly on `d` and `f`: `mono_l` pushes the premises into a
  -- smaller Π through `Eval.tHasType`, whose `join` case is `join_sort`.
  -- The outputs are typed at the *same* sort as the Π, so that `join_sort`
  -- can merge two of them without cumulativity
  | forallE {n k} {A B : VExpr} {d : Shape n} {f : ShapeFun n} {j : Univ} :
    HasType Δ d.T .type →
    (∀ e ∈ f, HasType Δ e.out.T (.sort j)) →
    Shape.WF (n := n+1) Δ (.forallE A B d f) →
    HasType Δ (Shape.T (n := n+1) (.forallE A B d f)) (Shape.T (n := k) (.sort j))
  -- the shape is pinned, the graph is not: `g` is any graph below the
  -- generator `g₀`, which is where the codomain witnesses live
  | lam {n n₀ n'} {A₀ : VExpr} {g : ShapeFun n} {f : ShapeFun n'}
      {A B : VExpr} {d : Shape n'} {g₀ : List (Entry (Shape n₀) × TShape)} :
    HasType Δ d.T .type →
    (∀ e ∈ f, HasType Δ e.out.T .type) →
    Shape.WF (n := n+1) Δ (.lam A₀ g) →
    Shape.WF (n := n'+1) Δ (.forallE A B d f) →
    ShapeFun.WFE (Shape.WF Δ) (g₀.map (·.1)) →
    (∀ e ∈ g, TEvaluates Δ (g₀.map (·.1)) A₀ e.tm e.inp.T e.out.T) →
    (∀ e ∈ g₀, TEvaluates Δ f A e.1.tm e.1.inp.T e.2) →
    (∀ e ∈ g₀, HasType Δ e.1.out.T e.2) →
    -- the domain label is the Π's domain: intgrah's `Section` condition
    TyEq Δ A₀ A →
    HasType Δ (Shape.T (n := n+1) (.lam A₀ g)) (Shape.T (n := n'+1) (.forallE A B d f))
  -- an inductive application is a type at every sort that admits the block's sort: above
  -- `Prop` when the block is, at every sort when it is in `Prop`; its field code is a type
  | ind {n k} {s : Name} {ls : List VLevel} {as : List VExpr} {fc : Shape n} {j : Univ} :
    Shape.WF (n := n+1) Δ (.ind s ls as fc) →
    (∀ d t, LModel.env.inducts s = some (d, t) → (Univ.mk (d.level.inst ls)).rel ≤ j.rel) →
    HasType Δ fc.T .type →
    HasType Δ (Shape.T (n := n+1) (.ind s ls as fc)) (Shape.T (n := k) (.sort j))
  -- a constructor shape is typed at an application of its type former, when that is not a
  -- proposition: what its fields are is read where it is used (`Interp.recConst`)
  | ctor {n k} {cn : Name} {ls : List VLevel} {ps fl : List VExpr} {fv : List (Shape n)}
      {s : Name} {ls' : List VLevel} {as : List VExpr} {fc : Shape k} {d t T c} :
    Shape.WF (n := n+1) Δ (.ctor cn ls ps fl fv) →
    Shape.WF (n := k+1) Δ (.ind s ls' as fc) → HasType Δ fc.T .type →
    CtorSpec cn d t T c → T.name = s →
    (T.ctors = [c] → c.fields ≠ [] → List.Forall₂ (· ≈ ·) ls ls' ∧
      SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList (as.take d.params.length))
        (d.params.map (·.instL ls)).reverse) →
    (Univ.mk (d.level.inst ls')).rel = true →
    HasType Δ (Shape.T (n := n+1) (.ctor cn ls ps fl fv)) (Shape.T (n := k+1) (.ind s ls' as fc))
  /-- `Quot.{u} α r` is a type at every sort that admits `Sort u`. -/
  | quot {n k} {ls : List VLevel} {as : List VExpr} {j : Univ} :
    Shape.WF (n := n+1) Δ (.quot ls as) →
    (∀ u, ls = [u] → (Univ.mk u).rel ≤ j.rel) →
    HasType Δ (Shape.T (n := n+1) (.quot ls as)) (Shape.T (n := k) (.sort j))
  /-- A `Quot.mk` shape is typed at a quotient type that is not a proposition; what its element
  is, is read where it is used (`Interp.liftConst`). -/
  | qmk {n k} {ls ls' : List VLevel} {as as' : List VExpr} {y : Shape n} :
    Shape.WF (n := n+1) Δ (.qmk ls as y) → Shape.WF (n := k+1) Δ (.quot ls' as') →
    (∀ u, ls' = [u] → (Univ.mk u).rel = true) →
    HasType Δ (Shape.T (n := n+1) (.qmk ls as y)) (Shape.T (n := k+1) (.quot ls' as'))

/-- A constructor shape of a one-constructor type typed at an inductive code named `T₀`: `T₀` is
an application of the type former at levels equivalent to the shape's and parameters related to
the shape's. -/
theorem TShape.HasType.ctor_named {Δ : List VExpr} (hΔ : ⊢ Δ) {n k cn ls ps fl fv s ls' as fc T₀}
    (h : HasType Δ (Shape.T (n := n+1) (.ctor cn ls ps fl fv))
      (Shape.T (n := k+1) (.ind s ls' as fc)))
    (hC : Shape.WF (n := k+1) Δ (.ind s ls' as fc) (some T₀)) {d t T c} (hc : CtorSpec cn d t T c)
    (h1 : T.ctors = [c]) (hne : fl ≠ []) :
    T.name = s ∧ ∃ ls₂ as₂, List.Forall₂ (· ≈ ·) ls ls₂ ∧ (∀ l ∈ ls₂, l.WF LModel.U) ∧
      as₂.length = d.params.length + T.indices.length ∧
      SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList (as₂.take d.params.length))
        (d.params.map (·.instL ls)).reverse ∧
      (T₀ = VExpr.appN (.const T.name ls₂) as₂ ∨ TyEq Δ T₀ (VExpr.appN (.const T.name ls₂) as₂)) := by
  cases h with
  | ctor hw hwi hfc hc' hn hpl hr =>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  refine ⟨hn, ?_⟩
  subst hn
  obtain ⟨-, ⟨ls₂, as₂, hl, hT₀⟩, -⟩ := hC
  obtain ⟨-, -, d', t', T', c', hc'', hlsx, -, hlenx, hp, -, hf, -, Wf⟩ := hw.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc''
  have hne' : c.fields ≠ [] := fun e => hne (List.eq_nil_of_length_eq_zero (hf.trans (by simp [e])))
  obtain ⟨hlv, hps⟩ := hpl h1 hne'
  have hp2 := hl.params hc.1.ind
  obtain ⟨-, hl21, d₂, t₂, T₂, hT₂, hls₀, hls₂, -, -, has₂, -⟩ := hl
  obtain ⟨rfl, rfl, rfl⟩ := hc.1.ind.unique hT₂
  have hW := SubstEq.instL_congr hΔ hls₀ hlsx (forall₂_equiv_symm hlv) hc.1.ind.params_tele
    (by rw [List.map_reverse]; exact hp2)
  rw [List.map_reverse] at hW
  exact ⟨ls₂, as₂, forall₂_equiv_trans hlv hl21, hls₂, has₂, hps.trans hΔ hW, hT₀⟩

theorem Bool.le_trans' {a b c : Bool} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  revert h₁ h₂; cases a <;> cases b <;> cases c <;> decide

/-- The sort an inductive application lives in moves with its levels. -/
theorem ind_rel_congr {d : VInductDecl} {ls ls' : List VLevel}
    (h : List.Forall₂ (· ≈ ·) ls ls') :
    (Univ.mk (d.level.inst ls')).rel = (Univ.mk (d.level.inst ls)).rel := by
  rw [Univ.sound (VLevel.inst_congr (VLevel.equiv_def'.2 rfl) h)]

/-- **Everything a shape is typed at is a type.** -/
theorem TShape.HasType.isType {Δ : List VExpr} {m a : TShape}
    (H : m.HasType Δ a) : a.HasType Δ .type := by
  induction H with
  | bot hA => exact hA
  | sort | forallE | ind => exact .sort rfl
  | lam hd hf _ hwPi => exact .forallE hd hf hwPi
  | ctor _ hwi hfc => exact .ind hwi (fun _ _ _ => Bool.le_true _) hfc
  | quot => exact .sort rfl
  | qmk _ hwi => exact .quot hwi fun _ _ => Bool.le_true _

/-- The sort a quotient type lives in moves with its level. -/
theorem quot_rel_congr {ls ls' : List VLevel} (h : List.Forall₂ (· ≈ ·) ls ls') {u' : VLevel}
    (e : ls' = [u']) : ∃ u, ls = [u] ∧ (Univ.mk u).rel = (Univ.mk u').rel := by
  subst e
  cases h with | cons h t => cases t; exact ⟨_, rfl, by rw [Univ.sound h]⟩

/-- Sorts are injective at every level. -/
theorem Shape.sort_inj {n} {r r' : Univ} (h : (.sort r : Shape n) = .sort r') :
    r = r' := by cases n <;> cases h <;> rfl

/-- The level at which a sort is written as the type is immaterial.  Needed
because the `forallE` clause types its outputs at the same sort as the Π
itself, so moving the Π's sort to another level has to move theirs. -/
theorem TShape.HasType.sort_level {Δ : List VExpr} {m a : TShape}
    (H : m.HasType Δ a) {k' : Nat} {j : Univ} (ha : a.2 = .sort j) :
    m.HasType Δ (Shape.T (n := k') (.sort j)) := by
  induction H generalizing k' j with
  | bot => exact .bot (.sort rfl)
  | sort hj => exact Shape.sort_inj ha ▸ .sort hj
  | forallE hd hf hw _ ihf => exact Shape.sort_inj ha ▸ .forallE hd (fun e he => ihf e he rfl) hw
  | ind hw hr hfc => exact Shape.sort_inj ha ▸ .ind hw hr hfc
  | quot hw hr => exact Shape.sort_inj ha ▸ .quot hw hr
  -- the type is a pinned Π, so it is not a sort outright
  | lam => cases ha
  | ctor => cases ha
  | qmk => cases ha

/-- Inversion at a Π, when the type is a sort.  `cases` needs the type to
be a variable — `Shape.sort` at a variable level is a stuck `match`, so it
does not unify with itself — which is why this is a lemma rather than a
`cases` at the use site. -/
theorem TShape.HasType.forallE_inv {Δ : List VExpr} {n} {A B : VExpr} {d : Shape n}
    {f : ShapeFun n} {a : TShape} {j : Univ}
    (H : (Shape.T (n := n+1) (.forallE A B d f)).HasType Δ a)
    (ha : a.2 = .sort j) :
    d.T.HasType Δ .type ∧
      (∀ e ∈ f, e.out.T.HasType Δ (.sort j)) ∧
      Shape.WF (n := n+1) Δ (.forallE A B d f) := by
  cases H with
  | forallE hd hf hw =>
    cases Shape.sort_inj ha
    exact ⟨hd, fun e he => (hf e he).sort_level rfl, hw⟩

/-- Inversion at an inductive application, when the type is a sort. -/
theorem TShape.HasType.ind_inv {Δ : List VExpr} {n} {s : Name} {ls : List VLevel}
    {as : List VExpr} {fc : Shape n} {a : TShape} {j : Univ}
    (H : (Shape.T (n := n+1) (.ind s ls as fc)).HasType Δ a) (ha : a.2 = .sort j) :
    Shape.WF (n := n+1) Δ (.ind s ls as fc) ∧
      (∀ d t, LModel.env.inducts s = some (d, t) → (Univ.mk (d.level.inst ls)).rel ≤ j.rel) ∧
      fc.T.HasType Δ .type := by
  cases H with
  | ind hw hr hfc => cases Shape.sort_inj ha; exact ⟨hw, hr, hfc⟩

/-- **Right monotonicity.**  At `lam` the type may grow and the clause takes
it by transitivity; at the rigid types — the sorts — it can only change
level, and the clause is re-applied at the new one. -/
theorem TShape.HasType.mono_r {Δ : List VExpr} (hΔ : ⊢ Δ) {m a : TShape}
    (H : m.HasType Δ a) (a' : TShape) (h : a.LE Δ a')
    (hA' : a'.HasType Δ .type) : m.HasType Δ a' := by
  induction H generalizing a' with
  | bot => exact .bot hA'
  | sort hj => show HasType Δ _ ⟨a'.1, a'.2⟩; rw [LE.sort_eq hΔ h]; exact .sort hj
  | forallE hd hf hw =>
    show HasType Δ _ ⟨a'.1, a'.2⟩
    rw [LE.sort_eq hΔ h]
    exact .forallE hd (fun e he => (hf e he).sort_level rfl) hw
  | ind hw hr hfc => show HasType Δ _ ⟨a'.1, a'.2⟩; rw [LE.sort_eq hΔ h]; exact .ind hw hr hfc
  -- the type is pinned, so a bigger one is a bigger Π, and it is the
  -- *codomain* witnesses that move: `hg₀ev` are lookups in the Π's graph, and a bigger graph covers them (`TEvaluates.trans`).
  -- The new Π's own premises are read off `hA'`, which says it is a type
  | lam hd hf hwg hwPi hwg₀ hg hg₀ev hg₀ty hdom =>
    obtain ⟨k, s⟩ := a'
    obtain ⟨M, hnM, hkM, h2⟩ := h.src_succ
    cases k with | zero => cases s <;> cases h2 | succ k
    cases s with | forallE A' B' d' f' => ?_ | _ => cases h2
    obtain ⟨hd', hf', hw'⟩ := hA'.forallE_inv rfl
    obtain ⟨hPi, _, hcov⟩ := h.forallE_decomp hΔ hw' (.refl hw'.2.2.2.1)
    refine .lam hd' hf' hwg hw' hwg₀ hg (fun e he => ?_) hg₀ty (hdom.trans hPi.1)
    exact ((hg₀ev e he).trans hΔ hcov).retype hPi.1
  -- the type is an inductive application, and above it there are only equal ones
  | @ctor _ _ _ ls₁ _ _ _ s₀ ls₀ as₀ _ _ _ _ _ hw _ _ hc hn hpl hr =>
    obtain ⟨k, s⟩ := a'
    obtain ⟨M, _, _, h2⟩ := h.src_succ
    cases k with | zero => cases s <;> cases h2 | succ k
    cases s with | ind s' ls'' as'' fc' => ?_ | _ => cases h2
    have hl : IndLabelEq Δ s₀ ls₀ as₀ s' ls'' as'' := h2.1
    obtain rfl := hl.1
    have hwi : Shape.WF (n := k+1) Δ (.ind s₀ ls'' as'' fc') := by cases hA'; assumption
    have hfc : HasType Δ fc'.T .type := by cases hA'; assumption
    refine .ctor hw hwi hfc hc hn (fun h1 hne => ?_) (ind_rel_congr hl.2.1 ▸ hr)
    obtain ⟨hlv, hps⟩ := hpl h1 hne
    refine ⟨forall₂_equiv_trans hlv hl.2.1, ?_⟩
    have hp := hl.params (hn ▸ hc.1.ind)
    obtain ⟨-, -, d', t', T', hT', hls₀, -, -⟩ := hl
    obtain ⟨-, -, _, _, _, _, -, hls₁, -⟩ := hw.1
    have := SubstEq.instL_congr hΔ hls₀ hls₁ (forall₂_equiv_symm hlv)
      (hn ▸ hc.1.ind).params_tele (by rw [List.map_reverse]; exact hp)
    rw [List.map_reverse] at this
    exact hps.trans hΔ this
  | quot hw hr => show HasType Δ _ ⟨a'.1, a'.2⟩; rw [LE.sort_eq hΔ h]; exact .quot hw hr
  | @qmk _ _ _ ls₀ _ as₀ _ hw _ hr =>
    obtain ⟨k, s⟩ := a'
    obtain ⟨M, _, _, h2⟩ := h.src_succ
    cases k with | zero => cases s <;> cases h2 | succ k
    cases s with | quot ls'' as'' => ?_ | _ => cases h2
    have hl : QuotLabelEq Δ ls₀ as₀ ls'' as'' := h2
    have hwi : Shape.WF (n := k+1) Δ (.quot ls'' as'') := by cases hA'; assumption
    refine .qmk hw hwi fun u' e => ?_
    obtain ⟨u, rfl, hu⟩ := quot_rel_congr hl.2.2.1 e
    exact hu ▸ hr u rfl

/-- **Everything typed is well formed, and so is its type.**

The shape: a clause that carries a bound gets it from the order, which
carries the well-formedness of its lower bound; a clause whose subject is
pinned (`bot`, `sort`) has nothing to check.  The type: the clauses whose
type is not a sort carry its typing, so the induction hypothesis gives it,
and a sort is well formed outright. -/
theorem TShape.HasType.wf {Δ : List VExpr} {m a : TShape}
    (H : m.HasType Δ a) : m.WF Δ ∧ a.WF Δ := by
  induction H with
  | bot _ ih => exact ⟨.bot, ih.1⟩
  | sort => exact ⟨.sort, .sort⟩
  | forallE _ _ hw | ind hw => exact ⟨hw, .sort⟩
  | lam _ _ hwg hwPi => exact ⟨hwg, hwPi⟩
  | ctor hw hwi => exact ⟨hw, hwi⟩
  | quot hw => exact ⟨hw, .sort⟩
  | qmk hw hwi => exact ⟨hw, hwi⟩

/-- Typing does not see the level of its subject: `⟨n, m⟩` and
`⟨k, m.lift k⟩` are order-equivalent, and every clause reaches the subject
only through the order or a pin.  Its converse `lower_subject` is below. -/
theorem TShape.HasType.lift_subject {Δ : List VExpr} (hΔ : ⊢ Δ) {m a : TShape}
    (H : m.HasType Δ a) {k} (hk : m.1 ≤ k) : (m.lift k).HasType Δ a := by
  have succ_of {n k} (hk : n + 1 ≤ k) : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  induction H generalizing k with
  | bot hA => show HasType Δ ⟨k, _⟩ _; rw [Shape.lift_bot]; exact .bot hA
  | sort hj => show HasType Δ ⟨k, _⟩ _; rw [Shape.lift_sort]; exact .sort hj
  | forallE hd hf hw ihd ihf =>
    obtain ⟨k, rfl⟩ := succ_of hk
    have hn := Nat.le_of_succ_le_succ hk
    refine .forallE (ihd hn) (fun e he => ?_) ((Shape.lift_wf (Nat.succ_le_succ hn)).2 hw)
    obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_lift.1 he
    exact ihf e₀ he₀ hn
  | lam hd hf hwg hwPi hwg₀ hg hg₀ev hg₀ty hdom =>
    obtain ⟨k, rfl⟩ := succ_of hk
    have hn := Nat.le_of_succ_le_succ hk
    refine .lam hd hf ?_ hwPi hwg₀ (.lift_cover hΔ hn hwg.2.2.1 hg) hg₀ev hg₀ty hdom
    exact (Shape.lift_wf (Nat.succ_le_succ hn)).2 hwg
  | ind hw hr _ ihfc =>
    obtain ⟨k, rfl⟩ := succ_of hk
    have hn := Nat.le_of_succ_le_succ hk
    exact .ind ((Shape.lift_wf hk).2 hw) hr (ihfc hn)
  | ctor hw hwi hfc hc hn hpl hr =>
    obtain ⟨k, rfl⟩ := succ_of hk
    exact .ctor ((Shape.lift_wf hk).2 hw) hwi hfc hc hn hpl hr
  | quot hw hr =>
    obtain ⟨k, rfl⟩ := succ_of hk
    exact .quot hw hr
  | qmk hw hwi hr =>
    obtain ⟨k, rfl⟩ := succ_of hk
    exact .qmk ((Shape.lift_wf hk).2 hw) hwi hr

/-- **And the level of the subject can be lowered again.**  This is the
reflection direction that a level-indexed definition cannot have: it works
here because the one object a clause quantifies over, the codomain
generator `g₀`, sits at a level of its own, so `lift` does not touch it.  What is left is
entrywise, and `TEvaluates.lower_cover` does it.

With `lift_subject` this makes typing blind to the subject's level, which
is what lets `mono_l` at a sort be run at one fixed level. -/
theorem TShape.HasType.lower_subject {Δ : List VExpr} (hΔ : ⊢ Δ) {N} {y : Shape N} {k}
    (hk : N ≤ k) {a : TShape} (H : (y.lift k).T.HasType Δ a) :
    y.T.HasType Δ a := by
  induction N generalizing k a with
  | zero =>
    cases k with | zero => rwa [Shape.lift_self] at H | succ k
    cases y with
    | bot => cases H with | bot hA => exact .bot hA
    | sort r => cases H with | sort hj => exact .sort hj
  | succ N ih
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : N ≤ k := Nat.le_of_succ_le_succ hk
  cases y with
  | bot => cases H with | bot hA => exact .bot hA
  | sort r => cases H with | sort hj => exact .sort hj
  | forallE A B d f =>
    cases H with | forallE hd hf hw
    refine .forallE (ih hk' hd) (fun e he => ?_) ((Shape.lift_wf hk).1 hw)
    exact ih hk' (hf _ (ShapeFun.mem_lift.2 ⟨e, he, rfl⟩))
  | lam A₀ g =>
    cases H with | lam hd hf hwg hwPi hwg₀ hg hg₀ev hg₀ty hdom
    have hwg' := (Shape.lift_wf (s := .lam A₀ g) hk).1 hwg
    exact .lam hd hf hwg' hwPi hwg₀ (.lower_cover hΔ hk' hwg'.2.2.1 hg) hg₀ev hg₀ty hdom
  | ind =>
    cases H with | ind hw hr hfc => exact .ind ((Shape.lift_wf hk).1 hw) hr (ih hk' hfc)
  | ctor =>
    cases H with
    | ctor hw hwi hfc hc hn hpl hr =>
      exact .ctor ((Shape.lift_wf hk).1 hw) hwi hfc hc hn hpl hr
  | quot => cases H with | quot hw hr => exact .quot hw hr
  | qmk =>
    cases H with | qmk hw hwi hr => exact .qmk ((Shape.lift_wf hk).1 hw) hwi hr

/-- `⊥` is typed at `⊥`, since `⊥` is a type. -/
theorem TShape.HasType.bot_bot {Δ : List VExpr} {m : TShape} (h : m.2 = .bot) :
    m.HasType Δ .bot := by
  show HasType Δ ⟨m.1, m.2⟩ _
  rw [h]; exact .bot (.bot (.sort rfl))

/-- **Cumulativity**, which the sort-typed clauses build in: `forallE`
inherits it from its outputs and `sort` asks for any non-`Prop` sort.  Stated in
`sort_level`'s form, with the sort read off `a.2`, because `Shape.sort` at
a variable level is a stuck `match` and will not unify with itself. -/
theorem TShape.HasType.cumul {Δ : List VExpr} {m a : TShape}
    (H : m.HasType Δ a) {k' : Nat} {r s : Univ} (ha : a.2 = .sort r) (hrs : r.rel ≤ s.rel) :
    m.HasType Δ (Shape.T (n := k') (.sort s)) := by
  induction H generalizing k' r with
  | bot => exact .bot (.sort rfl)
  | @sort _ _ _ j hj =>
    cases Shape.sort_inj ha
    exact .sort (by revert hj hrs; cases Univ.rel j <;> cases Univ.rel s <;> decide)
  | lam => cases ha
  | forallE hd _ hw _ ihf =>
    cases Shape.sort_inj ha
    exact .forallE hd (fun e he => ihf e he rfl hrs) hw
  | ind hw hr hfc =>
    cases Shape.sort_inj ha
    exact .ind hw (fun d t h => Bool.le_trans' (hr d t h) hrs) hfc
  | ctor => cases ha
  | quot hw hr =>
    cases Shape.sort_inj ha
    exact .quot hw fun u h => Bool.le_trans' (hr u h) hrs
  | qmk => cases ha

/-- Typing at a sort reads only whether it is `Prop`. -/
theorem TShape.HasType.sort_rel {Δ : List VExpr} {m a : TShape}
    (H : m.HasType Δ a) {k' : Nat} {j j' : Univ} (ha : a.2 = .sort j) (hj : j.rel = j'.rel) :
    m.HasType Δ (Shape.T (n := k') (.sort j')) :=
  H.cumul ha (hj ▸ Bool.le_refl _)

/-- **Typed substitution.**  Every clause transports componentwise: the
labels by the term lemmas, the shapes by `Shape.WF.subst` and
`Shape.LE.subst`, and the lookups by `TEvaluates.subst`.

This is what the list-of-pairs generator buys.  With a *function*
`cs : Entry (Shape n₀) → TShape` (which is what strict positivity forces if
the witness is not to be quantified existentially inside the premise),
`fun e' => (cs e').subst τ` is the wrong reindexing — it gives
`cs (e.subst τ) |>.subst τ` where `(cs e).subst τ` is wanted.  A list is
reindexed by `List.map`, which has no such mismatch. -/
theorem TShape.HasType.subst {Δ Θ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ)
    (W : SubstEq Θ τ τ Δ) {m a : TShape} (H : m.HasType Δ a) :
    (m.subst τ).HasType Θ (a.subst τ) := by
  induction H with
  | bot _ ih => simp only [subst_T, Shape.subst_bot]; exact .bot ih
  | sort hj => simp only [subst_T, Shape.subst_sort]; exact .sort hj
  | forallE hd _ hw ihd ihf =>
    simp only [subst_T, Shape.subst_sort] at *
    refine .forallE ihd (fun e he => ?_) (hw.subst hΘ W)
    obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_subst.1 he
    exact ihf e₀ he₀
  | @lam _ _ _ _ _ _ _ _ _ g₀ _ _ hwg hwPi hwg₀ hg hg₀ev _ hdom ihd ihf ihg₀ty =>
    simp only [subst_T] at *
    refine .lam (g₀ := g₀.map fun p =>
        (⟨p.1.tm.subst τ, p.1.inp.subst τ, p.1.out.subst τ⟩, p.2.subst τ))
      ihd (fun e he => ?_) (hwg.subst hΘ W) (hwPi.subst hΘ W) ?_
      (fun e he => ?_) (fun e he => ?_) (fun e he => ?_) (hdom.subst hΘ W)
    · obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_subst.1 he
      exact ihf e₀ he₀
    · have := ShapeFun.WFE.subst_of (Δ := Δ) (Shape.WF.subst hΘ W) hwg₀
      simpa [ShapeFun.subst, List.map_map, Function.comp_def] using this
    · obtain ⟨e₀, he₀, rfl⟩ := ShapeFun.mem_subst.1 he
      have := (hg e₀ he₀).subst hΘ W
      simpa [ShapeFun.subst, List.map_map, Function.comp_def] using this
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact (hg₀ev p hp).subst hΘ W
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact ihg₀ty p hp
  | ind hw hr _ ihfc =>
    simp only [subst_T, Shape.subst_sort]
    exact .ind (hw.subst hΘ W) hr ihfc
  | ctor hw hwi _ hc hn hpl hr ihfc =>
    refine .ctor (hw.subst hΘ W) (hwi.subst hΘ W) ihfc hc hn (fun h1 hne => ?_) hr
    obtain ⟨hlv, hps⟩ := hpl h1 hne
    refine ⟨hlv, ?_⟩
    have := SubstEq.comp hΘ W hps
    simpa [VExpr.Subst.consList_comp, List.map_take] using this
  | quot hw hr =>
    simp only [subst_T, Shape.subst_sort]
    exact .quot (hw.subst hΘ W) hr
  | qmk hw hwi hr => exact .qmk (hw.subst hΘ W) (hwi.subst hΘ W) hr

/-- **The join of two types is a type.**  Only `forallE` has content: the join is componentwise, the domains join by the induction
hypothesis one level down, and the graphs append.  Everywhere else the join
is one of the two arguments, or the head mismatch makes `Compat` false, or
the shape cannot be typed at a sort at all — a λ is typed only below a Π,
which is not below a sort. -/
theorem TShape.HasType.join_sort {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {y z : Shape n} {a : TShape}
    {j : Univ} (ha : a.2 = .sort j) (hy : y.T.HasType Δ a)
    (hz : z.T.HasType Δ a) (hc : y.Compat Δ z) :
    (y.join z).T.HasType Δ a := by
  induction n generalizing a j with
  | zero => cases y with | bot => exact hz | sort r => cases z <;> exact hy
  | succ n ih
  cases y with
  | bot => exact hz
  | sort r =>
    cases z <;> first | exact hy | exact absurd hc (fun x => x)
  | forallE A B d f =>
    cases z with | forallE A' B' d' f' => ?_ | bot => exact hy | _ => cases hc
    have ⟨hd, hf, hw⟩ := hy.forallE_inv ha
    have ⟨hd', hf', hw'⟩ := hz.forallE_inv ha
    show HasType Δ _ ⟨a.1, a.2⟩
    rw [ha]
    refine .forallE (ih rfl hd hd' hc.2.1) (fun e he => ?_) (hw.join hΔ hc hw')
    match List.mem_append.1 he with
    | .inl h => exact hf e h
    | .inr h => exact hf' e h
  | lam g =>
    cases z with | lam g' => ?_ | bot => exact hy | _ => cases hc
    cases hy with | lam => cases ha
  | ind =>
    cases z with | ind => ?_ | _ => exact hy
    obtain ⟨hw, hr, hfc⟩ := hy.ind_inv ha
    obtain ⟨hw', _, hfc'⟩ := hz.ind_inv ha
    show HasType Δ _ ⟨a.1, a.2⟩
    rw [ha]
    exact .ind (Shape.WF.join hΔ hc hw hw') hr (ih rfl hfc hfc' hc.2)
  | ctor => cases hy with | ctor => cases ha
  | quot => exact hy
  | qmk => cases hy with | qmk => cases ha

/-- Everything the lookup returns is typed at a sort, when the graph's
outputs are.  `bot` is `⊥`, `entry` is the hypothesis, `lower` is the
lowering it is handed, and `join` is `join_sort`. -/
theorem ShapeFun.Eval.tHasType {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n}
    {A a : VExpr} {x : Shape n} {c : TShape} {j : Univ} (hc : c.2 = .sort j)
    (hty : ∀ e ∈ f, e.out.T.HasType Δ c)
    (hlow : ∀ {u v : Shape n}, u.LE Δ v → v.T.HasType Δ c →
      u.T.HasType Δ c)
    {y : Shape n} (h : f.Eval Δ (Shape.LE Δ) A a x y) : y.T.HasType Δ c := by
  induction h with
  | bot =>
    refine .bot ?_
    show TShape.HasType Δ ⟨c.1, c.2⟩ _
    rw [hc]; exact .sort rfl
  | entry e he => exact hty e he
  | lower hle _ ih => exact hlow hle ih
  | join hcj _ _ ih₁ ih₂ => exact ih₁.join_sort hΔ hc ih₂ hcj

/-- **Left monotonicity at a sort, at a fixed level.**

This can be an induction on the level where the general `mono_l` cannot:
at a sort the `lam` clause never arises — a λ is typed only below a Π,
which is not below a sort — so the
existentially chosen `n₀`, which can sit *above* the subject's level, never
appears.  Both shapes being at one level is what keeps the components at
`N`, where the induction hypothesis lives; `TShape.LE` would put them at a
`max` that the smaller shape can push arbitrarily high. -/
theorem TShape.HasType.mono_l_sort_T {Δ : List VExpr} (hΔ : ⊢ Δ) {N} {y y' : Shape N}
    {a : TShape} {j : Univ} (ha : a.2 = .sort j) (hy : y.T.HasType Δ a)
    (hle : y'.LE Δ y) : y'.T.HasType Δ a := by
  induction N generalizing a j with
  | zero =>
    cases hy with
    | bot hA => cases Shape.le_bot_iff.1 hle; exact .bot hA
    | sort hj =>
      match Shape.le_sort hle with
      | .inl hb => cases hb; exact .bot (.sort rfl)
      | .inr hs => cases hs; exact .sort hj
  | succ N ih
  cases hy with
  | bot hA => cases Shape.le_bot_iff.1 hle; exact .bot hA
  | sort hj =>
    match Shape.le_sort hle with
    | .inl hb => cases hb; exact .bot (.sort rfl)
    | .inr hs => cases hs; exact .sort hj
  | forallE hd hf hw =>
    match Shape.le_forallE hle with
    | .inl hb => cases hb; exact .bot (.sort rfl)
    | .inr ⟨A', B', d', f', hs, _, hdd, hff⟩ =>
      cases hs
      refine .forallE (ih rfl hd hdd) (fun e he => ?_) hle.wf
      refine ((hff.1 e he).tHasType hΔ ha ?_ fun hle' hv => ih ha hv hle').sort_level rfl
      exact fun e he => (hf e he).sort_level rfl
  | ind hw hr hfc =>
    match Shape.le_ind hle with
    | .inl hb => cases hb; exact .bot (.sort rfl)
    | .inr ⟨_, _, _, hs, hl, hfcle⟩ =>
      cases hs
      exact .ind hle.wf (fun d t h => ind_rel_congr hl.2.1 ▸ hr d t h) (ih rfl hfc hfcle)
  | quot hw hr =>
    match Shape.le_quot hle with
    | .inl hb => cases hb; exact .bot (.sort rfl)
    | .inr ⟨_, _, hs, hl⟩ =>
      cases hs
      refine .quot hle.wf fun u' e => ?_
      obtain ⟨u, rfl, hu⟩ := quot_rel_congr (forall₂_equiv_symm hl.2.2.1) e
      exact hu ▸ hr u rfl
  -- a λ is typed only at a Π, which is not a sort, so `ha` refutes it
  -- outright now that the type is pinned
  | lam => cases ha
  | ctor => cases ha
  | qmk => cases ha

/-- **Left monotonicity at a sort**, with the two shapes at any levels.
`lift_subject` puts both at the level the order compares them at,
`mono_l_sort_T` does the work there, and `lower_subject` brings the smaller
one back down. -/
theorem TShape.HasType.mono_l_sort {Δ : List VExpr} (hΔ : ⊢ Δ) {m a : TShape}
    {j : Univ} (ha : a.2 = .sort j) (H : m.HasType Δ a)
    {m' : TShape} (h : m'.LE Δ m) : m'.HasType Δ a :=
  lower_subject hΔ (Nat.le_max_left ..)
    (mono_l_sort_T hΔ ha (H.lift_subject hΔ (Nat.le_max_right ..)) h)

/-- **Left monotonicity.**  Where the clause carries a bound the smaller
shape slides down it by transitivity; where the subject is pinned, `⊥` is
all that sits strictly below, and the `bot` clause takes it. -/
theorem TShape.HasType.mono_l {Δ : List VExpr} (hΔ : ⊢ Δ) {m a : TShape}
    (H : m.HasType Δ a) {m' : TShape} (h : m'.LE Δ m) :
    m'.HasType Δ a := by
  induction H generalizing m' with
  | bot hA => show HasType Δ ⟨m'.1, m'.2⟩ _; rw [le_bot hΔ rfl h]; exact .bot hA
  | sort hj =>
    obtain ⟨j, s⟩ := m'
    cases j with
    | zero => cases s with | bot => exact .bot (.sort rfl) | sort r' => exact .sort hj
    | succ j
    obtain ⟨M, _, _, h2⟩ := h.src_succ
    rw [Shape.lift_sort] at h2
    cases s <;> first | exact .bot (.sort rfl) | exact .sort hj | exact absurd h2 (fun x => x)
  -- a Π is typed at a sort, so it is `mono_l_sort`'s business:
  -- the components sit one level down, where the order compares them
  -- levelwise and the induction on the level reaches them
  | forallE hd hf hw => exact mono_l_sort hΔ rfl (.forallE hd hf hw) h
  | ind hw hr hfc => exact mono_l_sort hΔ rfl (.ind hw hr hfc) h
  -- the λ-shape is pinned, so a smaller one is `⊥` or another λ, whose
  -- graph the order covers by `g` at a level above both; `of_cover_lift`
  -- brings that coverage back down and composes it with `g`'s own
  | lam hd hf hwg hwPi hwg₀ hg hg₀ev hg₀ty hdom =>
    obtain ⟨j, s⟩ := m'
    obtain ⟨M, hnM, hjM, h2⟩ := h.at_succ
    cases j with
    | zero => cases s <;> first | exact .bot (.forallE hd hf hwPi) | exact absurd h2 (fun x => x)
    | succ j
    cases s with | bot => exact .bot (.forallE hd hf hwPi) | lam A' g' => ?_ | _ => cases h2
    have hwg' : Shape.WF (n := j+1) Δ (.lam A' g') := (Shape.lift_wf hjM).1 h2.wf
    exact .lam hd hf hwg' hwPi hwg₀ (h.lam_decomp hΔ hwg hg) hg₀ev hg₀ty (h2.2.2.2.1.trans hdom)
  -- a constructor shape is pinned too: below it is `⊥` or one of the same constructor
  | ctor hw hwi hfc hc hn hpl hr =>
    obtain ⟨j, s⟩ := m'
    obtain ⟨M, _, hjM, h2⟩ := h.at_succ
    have hbot : HasType Δ (Shape.T (n := j) .bot) _ :=
      .bot (.ind hwi (fun _ _ _ => Bool.le_true _) hfc)
    cases j with
    | zero => cases s with | bot => exact hbot | sort => cases h2
    | succ j
    cases s with
    | bot => exact hbot
    | ctor cn' ls'' ps' fl' fv' =>
      have hl : CtorLabelEq Δ cn' _ _ _ _ _ _ _ := h2.1
      obtain rfl := hl.1
      refine .ctor ((Shape.lift_wf hjM).1 h2.wf) hwi hfc hc hn (fun h1 hne => ?_) hr
      obtain ⟨hlv, hps⟩ := hpl h1 hne
      refine ⟨forall₂_equiv_trans hl.2.1 hlv, ?_⟩
      have hp := hl.params hc
      have hl21 := hl.2.1
      obtain ⟨-, -, _, _, _, _, -, hls'', hls₁, -⟩ := hl
      have := SubstEq.instL_congr hΔ hls₁ hls'' (forall₂_equiv_symm hl21)
        hc.1.ind.params_tele (by rw [List.map_reverse]; exact hps)
      rw [List.map_reverse] at this
      exact hp.trans hΔ this
    | _ => cases h2
  | quot hw hr => exact mono_l_sort hΔ rfl (.quot hw hr) h
  | qmk hw hwi hr =>
    obtain ⟨j, s⟩ := m'
    obtain ⟨M, _, hjM, h2⟩ := h.at_succ
    have hbot : HasType Δ (Shape.T (n := j) .bot) _ := .bot (.quot hwi fun _ _ => Bool.le_true _)
    cases j with
    | zero => cases s with | bot => exact hbot | sort => cases h2
    | succ j
    cases s with
    | bot => exact hbot
    | qmk => exact .qmk ((Shape.lift_wf hjM).1 h2.wf) hwi hr
    | _ => cases h2

/-! ## Proof irrelevance, over `TShape`

`HasType Δ a .prop → HasType Δ x a → x = ⊥`.  `popl27`'s `HasType.proofIrrel`
and the shape-level content of the syntactic `proofIrrel` rule. -/

/-- The join of two types at one sort is a type at that sort, over
`TShape`: both sides go up to the level the join is taken at. -/
theorem TShape.HasType.join_sort' {Δ : List VExpr} (hΔ : ⊢ Δ) {y z c : TShape}
    {j : Univ} (hc : c.2 = .sort j) (hy : y.HasType Δ c)
    (hz : z.HasType Δ c) (hyz : y.Compat Δ z) :
    (y.join z).HasType Δ c := by
  refine (hy.lift_subject hΔ (Nat.le_max_left ..)).join_sort hΔ hc ?_ hyz
  exact hz.lift_subject hΔ (Nat.le_max_right ..)

/-! ### Concatenating two generators

`HasType.lam` certifies a graph by a *generator*: a
list of entries paired with codes, covering the graph, each code a lookup
in the type's codomain graph and each output typed at its code.  Joining
two such shapes appends the graphs, so the generators concatenate — after
lifting both to a common level, since a generator is a list at one level.
These four lemmas are that concatenation. -/

/-- The common level's lifted generator. -/
abbrev TShape.liftGen {n : Nat} (m : Nat) (g₀ : List (Entry (Shape n) × TShape)) :
    List (Entry (Shape m) × TShape) :=
  g₀.map fun p => ((⟨p.1.tm, p.1.inp.lift m, p.1.out.lift m⟩ : Entry (Shape m)), p.2)

theorem TShape.liftGen_map {n m : Nat} {g₀ : List (Entry (Shape n) × TShape)} :
    (liftGen m g₀).map (·.1) = ShapeFun.lift (Shape.lift m) (g₀.map (·.1)) := by
  simp [liftGen, ShapeFun.lift, List.map_map, Function.comp_def]

theorem join_gen_wf {Δ : List VExpr} {n₀ n₀'}
    {g₀ : List (Entry (Shape n₀) × TShape)} {g₀' : List (Entry (Shape n₀') × TShape)}
    (hw : ShapeFun.WFE (Shape.WF Δ) (g₀.map (·.1)))
    (hw' : ShapeFun.WFE (Shape.WF Δ) (g₀'.map (·.1))) :
    ShapeFun.WFE (Shape.WF Δ)
      ((TShape.liftGen (max n₀ n₀') g₀ ++ TShape.liftGen (max n₀ n₀') g₀').map (·.1)) := by
  intro e he
  rw [List.map_append] at he
  have lifted {k} (hk : k ≤ max n₀ n₀') {h : List (Entry (Shape k) × TShape)}
      (hh : ShapeFun.WFE (Shape.WF Δ) (h.map (·.1)))
      (he : e ∈ (TShape.liftGen (max n₀ n₀') h).map (·.1)) :
      e.inp.WF Δ ∧ e.out.WF Δ := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨(Shape.lift_wf hk).2 (hh q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)).1,
      (Shape.lift_wf hk).2 (hh q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)).2⟩
  match List.mem_append.1 he with
  | .inl h => exact lifted (Nat.le_max_left ..) hw h
  | .inr h => exact lifted (Nat.le_max_right ..) hw' h

theorem join_gen_cover {Δ : List VExpr} (hΔ : ⊢ Δ) {n n₀ n₀'}
    {g g' : ShapeFun n} {g₀ : List (Entry (Shape n₀) × TShape)}
    {g₀' : List (Entry (Shape n₀') × TShape)}
    (hw : ShapeFun.WFE (Shape.WF Δ) (g₀.map (·.1)))
    (hw' : ShapeFun.WFE (Shape.WF Δ) (g₀'.map (·.1)))
    (hg : ∀ e ∈ g, TEvaluates Δ (g₀.map (·.1)) Ty e.tm e.inp.T e.out.T)
    (hg' : ∀ e ∈ g', TEvaluates Δ (g₀'.map (·.1)) Ty e.tm e.inp.T e.out.T) :
    ∀ e ∈ g ++ g', TEvaluates Δ
      ((TShape.liftGen (max n₀ n₀') g₀ ++ TShape.liftGen (max n₀ n₀') g₀').map (·.1))
      Ty e.tm e.inp.T e.out.T := by
  intro e he
  rw [List.map_append]
  match List.mem_append.1 he with
  | .inl h =>
    refine TEvaluates.mono_graph (fun d hd => List.mem_append.2 (.inl hd)) ?_
    rw [TShape.liftGen_map]
    exact (hg e h).lift_graph hΔ (Nat.le_max_left ..) hw
  | .inr h =>
    refine TEvaluates.mono_graph (fun d hd => List.mem_append.2 (.inr hd)) ?_
    rw [TShape.liftGen_map]
    exact (hg' e h).lift_graph hΔ (Nat.le_max_right ..) hw'

theorem join_gen_code {Δ : List VExpr} (hΔ : ⊢ Δ) {n' n₀ n₀'} {f : ShapeFun n'}
    {g₀ : List (Entry (Shape n₀) × TShape)} {g₀' : List (Entry (Shape n₀') × TShape)}
    (hw : ShapeFun.WFE (Shape.WF Δ) (g₀.map (·.1)))
    (hw' : ShapeFun.WFE (Shape.WF Δ) (g₀'.map (·.1)))
    (hev : ∀ e ∈ g₀, TEvaluates Δ f Ty e.1.tm e.1.inp.T e.2)
    (hev' : ∀ e ∈ g₀', TEvaluates Δ f Ty e.1.tm e.1.inp.T e.2) :
    ∀ e ∈ TShape.liftGen (max n₀ n₀') g₀ ++ TShape.liftGen (max n₀ n₀') g₀',
      TEvaluates Δ f Ty e.1.tm e.1.inp.T e.2 := by
  intro e he
  have lifted {k} (hk : k ≤ max n₀ n₀') {h : List (Entry (Shape k) × TShape)}
      (hh : ShapeFun.WFE (Shape.WF Δ) (h.map (·.1)))
      (hhev : ∀ e ∈ h, TEvaluates Δ f Ty e.1.tm e.1.inp.T e.2)
      (he : e ∈ TShape.liftGen (max n₀ n₀') h) :
      TEvaluates Δ f Ty e.1.tm e.1.inp.T e.2 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    refine (hhev p hp).mono_inp hΔ (TShape.LE.le_lift hΔ (m := p.1.inp.T) hk ?_)
    exact (hh p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)).1
  match List.mem_append.1 he with
  | .inl h => exact lifted (Nat.le_max_left ..) hw hev h
  | .inr h => exact lifted (Nat.le_max_right ..) hw' hev' h

theorem join_gen_ty {Δ : List VExpr} (hΔ : ⊢ Δ) {n₀ n₀'}
    {g₀ : List (Entry (Shape n₀) × TShape)} {g₀' : List (Entry (Shape n₀') × TShape)}
    (hty : ∀ e ∈ g₀, e.1.out.T.HasType Δ e.2)
    (hty' : ∀ e ∈ g₀', e.1.out.T.HasType Δ e.2) :
    ∀ e ∈ TShape.liftGen (max n₀ n₀') g₀ ++ TShape.liftGen (max n₀ n₀') g₀',
      e.1.out.T.HasType Δ e.2 := by
  intro e he
  have lifted {k} (hk : k ≤ max n₀ n₀') {h : List (Entry (Shape k) × TShape)}
      (hhty : ∀ e ∈ h, e.1.out.T.HasType Δ e.2)
      (he : e ∈ TShape.liftGen (max n₀ n₀') h) :
      e.1.out.T.HasType Δ e.2 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact (hhty p hp).lift_subject hΔ hk
  match List.mem_append.1 he with
  | .inl h => exact lifted (Nat.le_max_left ..) hty h
  | .inr h => exact lifted (Nat.le_max_right ..) hty' h

/-- Everything the `TShape` lookup returns is typed at a sort, when the
graph's outputs are.  `lower` is `mono_l_sort` and `join` is `join_sort'`;
the level-indexed `ShapeFun.Eval.tHasType` takes the lowering as a
hypothesis. -/
theorem TEvaluates.tHasType {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n}
    {A a : VExpr} {x c : TShape} {j : Univ} (hc : c.2 = .sort j)
    (hty : ∀ e ∈ f, e.out.T.HasType Δ c) {y : TShape} (h : TEvaluates Δ f A a x y) :
    y.HasType Δ c := by
  induction h with
  | bot =>
    refine .bot ?_
    show TShape.HasType Δ ⟨c.1, c.2⟩ _
    rw [hc]; exact .sort rfl
  | entry e he => exact hty e he
  | lower hle _ ih => exact ih.mono_l_sort hΔ hc hle
  | join hcj _ _ ih₁ ih₂ => exact ih₁.join_sort' hΔ hc ih₂ hcj

/-- A lookup in a graph whose outputs are all `⊥` is `⊥`. -/
theorem TEvaluates.eq_bot {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n}
    {A a : VExpr} {x : TShape} (hf : ∀ e ∈ f, e.out = .bot)
    {c : TShape} (h : TEvaluates Δ f A a x c) : c.2 = .bot := by
  induction h with
  | bot => rfl
  | entry e he => exact hf e he
  | lower hle _ ih => exact TShape.le_bot hΔ ih hle
  | join _ _ _ ih₁ ih₂ => exact TShape.join_eq_bot ih₁ ih₂

theorem TShape.HasType.bot_r {Δ : List VExpr} (_hΔ : ⊢ Δ) {x a : TShape}
    (ha : a.2 = .bot) (h : x.HasType Δ a) : x.2 = .bot := by
  cases h with
  | bot => rfl
  | sort | forallE | ind | quot => cases Shape.sort_ne_bot ha
  | lam => cases ha
  | ctor => cases ha
  | qmk => cases ha

/-- A sort is typed only at a non-`Prop` sort, so never at `.prop`.  The
hypothesis form is forced: `Shape.sort` at a variable level is a stuck
`match`, so the subject has to be a variable for `cases` to fire. -/
theorem TShape.HasType.sort_not_prop {Δ : List VExpr} {a : TShape} {j : Univ}
    (ha : a.2 = .sort j) (h : a.HasType Δ .prop) : False := by
  cases h with
  | bot => exact Shape.bot_ne_sort ha
  | sort hj => exact absurd hj (by decide)
  | forallE | ind | quot => cases ha

/-- **A proposition is inhabited only by `⊥`.**

`popl27`'s `HasType.proofIrrel`, by induction on the **derivation**: the
`lam` clause's own induction hypothesis — the one at `hg₀ty`, the codomain
generator — is exactly the recursive call needed. -/
theorem TShape.HasType.proofIrrel {Δ : List VExpr} (hΔ : ⊢ Δ) {x a : TShape}
    (h : x.HasType Δ a) (ha : a.HasType Δ .prop) : x.2 = .bot := by
  induction h with
  | bot => rfl
  | sort | forallE | ind | quot => cases ha.sort_not_prop rfl
  | ctor _ _ _ hc hn _ hr =>
    cases ha with
    | ind _ hr' =>
      have := hr' _ _ (hn ▸ hc.1.ind.inducts)
      rw [hr] at this; exact absurd this (by decide)
  | qmk _ hwi hr =>
    cases ha with
    | quot _ hr' =>
      obtain ⟨u, rfl⟩ : ∃ u, _ = [u] := by
        obtain ⟨_, h1, -⟩ := hwi.1; exact List.length_eq_one_iff.1 h1
      have := hr' u rfl
      rw [hr u rfl] at this; exact absurd this (by decide)
  | @lam n n₀ n' _ g f _ _ d g₀ _ _ hwg _ _ hg hg₀ev _ _ _ _ ihg₀ty
  obtain ⟨_, hf, _⟩ := ha.forallE_inv rfl
  -- each generator output is `⊥`: its type is a lookup in a graph whose
  -- own outputs are propositions, so the clause's induction hypothesis
  -- applies to it
  have hbot (e') (he' : e' ∈ g₀) : e'.1.out = .bot :=
    ihg₀ty e' he' ((hg₀ev e' he').tHasType hΔ rfl hf)
  have hbot' (e : Entry (Shape n₀)) (he : e ∈ g₀.map (·.1)) : e.out = .bot := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact hbot p hp
  -- so is every output of `g`, and a well-formed λ-shape has none
  cases g with | nil => cases hwg.1 rfl | cons e g'
  have hout : e.out = .bot := (hg e (.head _)).eq_bot hΔ hbot'
  cases hwg.2.1 e (.head _) (show e.out.IsBot by rw [hout]; cases n <;> trivial)

/-! ## Hereditarily typed shapes

`Interp.lam` puts an entry's input in the body's slot and `Adm` asks that
a slot be typed; η needs more, and so does the `app` case of `SoundTy`:
that the *inputs of that input* are typed one binder down, and that an
entry's *output* is again hereditarily typed at the codomain it is read
at.  Both are what the original's Π-decoder does — `arrow Q P F = λX. Q
(F (P X))` decodes the argument *and* the result (`Domain/Decoder/
FunctionRetraction.lean`) -- and `x : a ↔ p_a x = x` is its per-point
form.

`Named` is an **inductive** relation rather than a recursion on the code:
the codomain code an entry's output is read at is a *lookup* in the Π's
graph, so it is not a subterm of the code, and a least fixed point says
what is wanted without a measure.  It is deliberately **not** downward
closed; the form that is, `SoundTy`, is the saturating one. -/

/-- The graph a shape carries, if it carries one: a λ's. -/
def Shape.graph {n} : Shape (n+1) → List (Entry (Shape n))
  | .lam _ g => g
  | _ => []

/-- A shape's entries, levels forgotten. -/
def TShape.entries : TShape → List (Entry TShape)
  | ⟨0, _⟩ => []
  | ⟨_+1, s⟩ => s.graph.map (fun e => ⟨e.tm, e.inp.T, e.out.T⟩)

/-- A code whose decoder does more than filter: a Π, which binds, or an inductive application,
which reads its constructors' fields. -/
def TShape.IsBinder : TShape → Prop
  | ⟨0, _⟩ => False
  | ⟨_+1, .forallE ..⟩ => True
  | ⟨_+1, .ind ..⟩ => True
  | ⟨_+1, _⟩ => False

/-- A constructor shape's head: the constructor, its levels and parameter labels. -/
def TShape.ctorHead : TShape → Option (Name × List VLevel × List VExpr)
  | ⟨_+1, .ctor cn ls ps _ _⟩ => some (cn, ls, ps)
  | _ => none

/-- A constructor shape's fields, levels forgotten. -/
def TShape.fields : TShape → List TShape
  | ⟨_+1, .ctor _ _ _ _ fv⟩ => fv.map (·.T)
  | _ => []

/-- A constructor shape's field labels. -/
def TShape.fieldLabels : TShape → List VExpr
  | ⟨_+1, .ctor _ _ _ fl _⟩ => fl
  | _ => []

/-- A one-constructor type's constructor shape named `t`: at every stage, `t`'s allowed projections
are the shape's field labels, at the field types. -/
def TShape.ProjNamed (Δ : List VExpr) (x : TShape) (t : VExpr) : Prop :=
  ∀ cn ls ps d t₀ T c, x.ctorHead = some (cn, ls, ps) → CtorSpec cn d t₀ T c →
    T.ctors = [c] → ∀ Θ τ, ⊢ Θ → SubstEq Θ τ τ Δ →
    ∀ k l, x.fieldLabels[k]? = some l → (∀ j ≤ k, d.ProjAllowed c ls j) →
    Θ ⊢ (VExpr.proj T.name k t).subst τ ≡ l.subst τ :
      (c.fieldTy ls ps (x.fieldLabels.take k)).subst τ

theorem TShape.ProjNamed.congr {Δ : List VExpr} {x x' : TShape} {t : VExpr}
    (h : x.ProjNamed Δ t) (hh : x'.ctorHead = x.ctorHead) (hl : x'.fieldLabels = x.fieldLabels) :
    x'.ProjNamed Δ t := by
  intro cn ls ps d t₀ T c he; rw [hl]; exact h cn ls ps d t₀ T c (hh ▸ he)

theorem TShape.ProjNamed.of_ctorHead {Δ : List VExpr} {x : TShape} {t : VExpr}
    (h : x.ctorHead = none) : x.ProjNamed Δ t := by
  intro _ _ _ _ _ _ _ he; rw [h] at he; cases he

theorem TShape.ProjNamed.of_bot {Δ : List VExpr} {x : TShape} {t : VExpr} (h : x.2 = .bot) :
    x.ProjNamed Δ t := by
  obtain ⟨n, s⟩ := x
  change s = .bot at h; subst h
  exact .of_ctorHead (by cases n <;> rfl)

/-- The domain code of a Π-code; `⊥` for any other code. -/
def TShape.dom : TShape → TShape
  | ⟨_+1, .forallE _ _ d _⟩ => d.T
  | _ => TShape.bot

/-- A Π-code's domain label is `T`, up to a chain; any other code has no domain to check. -/
def TShape.DomAt (Δ : List VExpr) (T : VExpr) : TShape → Prop
  | ⟨_+1, .forallE A _ _ _⟩ => TyEq Δ A T
  | _ => True

/-- **The codes reached from a field telescope's code** along field labels and approximants: each
step looks the next field up in the current Π-code's graph, whose domain label is the field's
expected type `dt` at the labels so far, or gives up to `⊥`; two chains along the same arguments
join. -/
inductive TShape.Reach (Δ : List VExpr) (dt : List VExpr → VExpr) :
    List VExpr → TShape → List VExpr → List TShape → TShape → Prop where
  | nil {pre : List VExpr} {p : TShape} : Reach Δ dt pre p [] [] p
  | cons {pre : List VExpr} {n} {A B : VExpr} {d : Shape n} {g : ShapeFun n} {l : VExpr}
      {v q : TShape} {ls : List VExpr} {vs : List TShape} {r : TShape} :
    TyEq Δ A (dt pre) → TEvaluates Δ g A l v q → Reach Δ dt (pre ++ [l]) q ls vs r →
    Reach Δ dt pre (Shape.T (n := n+1) (.forallE A B d g)) (l :: ls) (v :: vs) r
  | skip {pre : List VExpr} {p : TShape} {l : VExpr} {v : TShape} {ls : List VExpr}
      {vs : List TShape} {r : TShape} :
    Reach Δ dt (pre ++ [l]) TShape.bot ls vs r → Reach Δ dt pre p (l :: ls) (v :: vs) r
  | join {pre : List VExpr} {p : TShape} {l : VExpr} {v : TShape} {ls : List VExpr}
      {vs : List TShape} {r r' : TShape} :
    Reach Δ dt pre p (l :: ls) (v :: vs) r → Reach Δ dt pre p (l :: ls) (v :: vs) r' →
    r.Compat Δ r' → Reach Δ dt pre p (l :: ls) (v :: vs) (r.join r')

/-- Lookups in two compatible Π-codes' graphs at one label and compatible inputs are
compatible: both are lookups in the joined graph. -/
theorem TEvaluates.compat₂ {Δ : List VExpr} (hΔ : ⊢ Δ) {n n'} {A B A' B' : VExpr}
    {d : Shape n} {g : ShapeFun n} {d' : Shape n'} {g' : ShapeFun n'}
    (hc : (Shape.T (n := n+1) (.forallE A B d g)).Compat Δ
      (Shape.T (n := n'+1) (.forallE A' B' d' g')))
    (hw : Shape.WF (n := n+1) Δ (.forallE A B d g))
    (hw' : Shape.WF (n := n'+1) Δ (.forallE A' B' d' g'))
    {l : VExpr} {v v' q q' : TShape} (hv : v.Compat Δ v') (hwv : v.WF Δ) (hwv' : v'.WF Δ)
    (h : TEvaluates Δ g A l v q) (h' : TEvaluates Δ g' A' l v' q') : q.Compat Δ q' := by
  have k₁ : n ≤ max n n' := Nat.le_max_left ..
  have k₂ : n' ≤ max n n' := Nat.le_max_right ..
  have hc' := (TShape.Compat.def (k := max n n' + 1) (Nat.succ_le_succ k₁)
    (Nat.succ_le_succ k₂)).1 hc
  have hw₁ := (Shape.lift_wf (o := none) (Nat.succ_le_succ k₁)).2 hw
  have hw₂ := (Shape.lift_wf (o := none) (Nat.succ_le_succ k₂)).2 hw'
  have hJ := hw₁.join hΔ hc' hw₂
  have hA : TyEq Δ A' A := hc'.1.1.symm
  have hwe (n) (A B : VExpr) (g : ShapeFun n) (h : ShapeFun.WF Δ A B (@Shape.WF _ Δ _) g) :
      g.WFE (Shape.WF Δ) := fun e he => ⟨(h.1 e he).2.2.1, (h.1 e he).2.2.2.forget⟩
  have h1 := (h.lift_graph hΔ k₁ (hwe _ _ _ _ hw.2.2.2.1)).mono_graph
    (f' := ShapeFun.lift (Shape.lift (max n n')) g ++ ShapeFun.lift (Shape.lift (max n n')) g')
    fun e he => List.mem_append_left _ he
  have h2 := ((h'.lift_graph hΔ k₂ (hwe _ _ _ _ hw'.2.2.2.1)).retype hA).mono_graph
    (f' := ShapeFun.lift (Shape.lift (max n n')) g ++ ShapeFun.lift (Shape.lift (max n n')) g')
    fun e he => List.mem_append_right _ he
  have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hwv hwv' hv
  exact TEvaluates.compat hΔ hJ.2.2.2.1.2 (TShape.WF.join hΔ hv hwv hwv')
    (h1.mono_inp hΔ hl₁) (h2.mono_inp hΔ hl₂)

namespace TShape.Reach
variable {Δ : List VExpr} {dt : List VExpr → VExpr}

/-- A chain from `⊥` ends in `⊥`. -/
theorem of_bot {pre ls vs r} {p : TShape} (hp : p.2 = .bot)
    (h : Reach Δ dt pre p ls vs r) : r.2 = .bot := by
  induction h with
  | nil => exact hp
  | cons => cases hp
  | skip _ ih => exact ih rfl
  | join _ _ _ ih₁ ih₂ => exact TShape.join_eq_bot (ih₁ hp) (ih₂ hp)

/-- From `⊥`, a chain gives up at every step. -/
theorem of_bot_chain : ∀ (pre ls : List VExpr) (vs : List TShape), ls.length = vs.length →
    Reach Δ dt pre TShape.bot ls vs TShape.bot
  | _, [], [], _ => .nil
  | pre, l :: ls, _ :: vs, h => .skip (of_bot_chain (pre ++ [l]) ls vs (by simpa using h))

theorem wf (hΔ : ⊢ Δ) {pre p ls vs r} (hp : p.WF Δ) (h : Reach Δ dt pre p ls vs r) :
    r.WF Δ := by
  induction h with
  | nil => exact hp
  | cons _ hev _ ih => exact ih (hev.wf hΔ fun e he => (hp.2.2.2.1.1 e he).2.2.2.forget)
  | skip _ ih => exact ih (TShape.WF.bot (n := 0))
  | join _ _ hc ih₁ ih₂ => exact TShape.WF.join hΔ hc (ih₁ hp) (ih₂ hp)

/-- Every code a chain reaches from a type is a type. -/
theorem code (hΔ : ⊢ Δ) {pre p ls vs r} (hp : p.HasType Δ .type) (h : Reach Δ dt pre p ls vs r) :
    r.HasType Δ .type := by
  induction h with
  | nil => exact hp
  | cons _ hev _ ih =>
    obtain ⟨_, hf, _⟩ := hp.forallE_inv rfl
    exact ih (hev.tHasType hΔ rfl hf)
  | skip _ ih => exact ih (.bot (.sort rfl))
  | join _ _ hc ih₁ ih₂ => exact (ih₁ hp).join_sort' hΔ rfl (ih₂ hp) hc

theorem mono_inp (hΔ : ⊢ Δ) {pre p ls vs vs' r} (h : Reach Δ dt pre p ls vs r)
    (hv : List.Forall₂ (TShape.LE Δ) vs vs') : Reach Δ dt pre p ls vs' r := by
  induction h generalizing vs' with
  | nil => cases hv; exact .nil
  | cons hA hev _ ih => cases hv with | cons h1 h2 => exact .cons hA (hev.mono_inp hΔ h1) (ih h2)
  | skip _ ih => cases hv with | cons _ h2 => exact .skip (ih h2)
  | join _ _ hc ih₁ ih₂ =>
    cases hv with | cons h1 h2 => exact .join (ih₁ (.cons h1 h2)) (ih₂ (.cons h1 h2)) hc

theorem subst {Θ : List VExpr} (hΘ : ⊢ Θ) {τ : Subst} (W : SubstEq Θ τ τ Δ)
    {dt' : List VExpr → VExpr} (hdt : ∀ pre, (dt pre).subst τ = dt' (pre.map (·.subst τ)))
    {pre p ls vs r} (h : Reach Δ dt pre p ls vs r) :
    Reach Θ dt' (pre.map (·.subst τ)) (p.subst τ) (ls.map (·.subst τ)) (vs.map (·.subst τ))
      (r.subst τ) := by
  induction h with
  | nil => exact .nil
  | cons hA hev _ ih =>
    have hA' := hA.subst hΘ W; rw [hdt] at hA'
    refine .cons hA' (hev.subst hΘ W) ?_
    simpa using ih
  | skip _ ih => exact .skip (by simpa [TShape.subst, TShape.bot] using ih)
  | join _ _ hc ih₁ ih₂ => rw [TShape.join_subst]; exact .join ih₁ ih₂ (hc.subst hΘ W)

/-- A chain along labels related to the first's moves to them. -/
theorem relabel (_hΔ : ⊢ Δ) {dt' : List VExpr → VExpr} {pre' p ls' vs r}
    (h : Reach Δ dt' pre' p ls' vs r) :
    ∀ {pre ls}, ls'.length = ls.length →
      (∀ j, j ≤ ls.length → TyEq Δ (dt' (pre' ++ ls'.take j)) (dt (pre ++ ls.take j))) →
      (∀ j l' l, ls'[j]? = some l' → ls[j]? = some l → Δ ⊢ l' ≡ l : dt' (pre' ++ ls'.take j)) →
      Reach Δ dt pre p ls vs r := by
  induction h with
  | nil =>
    intro pre ls hl _ _
    obtain rfl : ls = [] := List.eq_nil_of_length_eq_zero hl.symm
    exact .nil
  | @cons pre' n A B d g l' v q ls'₀ vs r hA hev _ ih =>
    intro pre ls hl hT hlab
    obtain ⟨l, ls₀, rfl⟩ : ∃ l ls₀, ls = l :: ls₀ := by
      cases ls with | nil => cases hl | cons l ls₀ => exact ⟨l, ls₀, rfl⟩
    have h0 := hT 0 (Nat.zero_le _)
    simp only [List.take_zero, List.append_nil] at h0
    have hl0 := hlab 0 l' l rfl rfl
    simp only [List.take_zero, List.append_nil] at hl0
    refine .cons (hA.trans h0) (hev.label ⟨hA.refl_l, (hA.symm).defeqDF hl0⟩) ?_
    refine ih (by simpa using hl) (fun j hj => ?_) (fun j a b ha hb => ?_)
    · have := hT (j+1) (by simp at hj ⊢; omega)
      simpa [List.take_succ_cons] using this
    · have := hlab (j+1) a b ha hb
      simpa [List.take_succ_cons] using this
  | skip _ ih =>
    intro pre ls hl hT hlab
    obtain ⟨l, ls₀, rfl⟩ : ∃ l ls₀, ls = l :: ls₀ := by
      cases ls with | nil => cases hl | cons l ls₀ => exact ⟨l, ls₀, rfl⟩
    refine .skip (ih (by simpa using hl) (fun j hj => ?_) (fun j a b ha hb => ?_))
    · have := hT (j+1) (by simp at hj ⊢; omega)
      simpa [List.take_succ_cons] using this
    · have := hlab (j+1) a b ha hb
      simpa [List.take_succ_cons] using this
  | join _ _ hc ih₁ ih₂ =>
    intro pre ls hl hT hlab
    obtain ⟨l, ls₀, rfl⟩ : ∃ l ls₀, ls = l :: ls₀ := by
      cases ls with | nil => cases hl | cons l ls₀ => exact ⟨l, ls₀, rfl⟩
    exact .join (ih₁ hl hT hlab) (ih₂ hl hT hlab) hc

theorem compat_cons (hΔ : ⊢ Δ) {pre : List VExpr} {n} {A B : VExpr} {d : Shape n}
    {g : ShapeFun n} {l : VExpr} {v q : TShape} {ls : List VExpr} {vs : List TShape} {r : TShape}
    (hev : TEvaluates Δ g A l v q)
    (ih : ∀ {p' vs' r'}, Reach Δ dt (pre ++ [l]) p' ls vs' r' → q.Compat Δ p' → q.WF Δ →
      p'.WF Δ → List.Forall₂ (TShape.Compat Δ) vs vs' → (∀ x ∈ vs, x.WF Δ) →
      (∀ x ∈ vs', x.WF Δ) → r.Compat Δ r')
    {p' : TShape} {L : List VExpr} {vs'' : List TShape} {r' : TShape}
    (h' : Reach Δ dt pre p' L vs'' r') (hL : L = l :: ls)
    (hc : (Shape.T (n := n+1) (.forallE A B d g)).Compat Δ p')
    (hw : (Shape.T (n := n+1) (.forallE A B d g)).WF Δ) (hw' : p'.WF Δ)
    (hvs : List.Forall₂ (TShape.Compat Δ) (v :: vs) vs'') (hwv : ∀ x ∈ v :: vs, x.WF Δ)
    (hwv' : ∀ x ∈ vs'', x.WF Δ) : r.Compat Δ r' := by
  induction h' with
  | nil => cases hL
  | cons _ hev' hrest' =>
    cases hL
    cases hvs with | cons hv hvs =>
    have hq := TEvaluates.compat₂ hΔ hc hw hw' hv (hwv _ (.head _)) (hwv' _ (.head _)) hev hev'
    exact ih hrest' hq (hev.wf hΔ fun e he => (hw.2.2.2.1.1 e he).2.2.2.forget)
      (hev'.wf hΔ fun e he => (hw'.2.2.2.1.1 e he).2.2.2.forget) hvs
      (fun x hx => hwv x (.tail _ hx)) (fun x hx => hwv' x (.tail _ hx))
  | skip hrest' => exact .bot_right' (hrest'.of_bot rfl)
  | join _ _ _ ih₁ ih₂ =>
    exact (TShape.Compat.join hΔ ((ih₁ ih hL hc hw' hvs hwv').symm hΔ)
      ((ih₂ ih hL hc hw' hvs hwv').symm hΔ)).symm hΔ

/-- **Two chains from compatible codes along the same labels and compatible inputs reach
compatible codes.** -/
theorem compat (hΔ : ⊢ Δ) {pre p ls vs r} (h : Reach Δ dt pre p ls vs r) :
    ∀ {p' vs' r'}, Reach Δ dt pre p' ls vs' r' → p.Compat Δ p' → p.WF Δ → p'.WF Δ →
      List.Forall₂ (TShape.Compat Δ) vs vs' → (∀ x ∈ vs, x.WF Δ) → (∀ x ∈ vs', x.WF Δ) →
      r.Compat Δ r' := by
  induction h with
  | nil =>
    intro p' vs' r' h' hc _ _ _ _ _
    cases h' with
    | nil => exact hc
  | cons _ hev _ ih =>
    intro p' vs' r' h' hc hw hw' hvs hwv hwv'
    exact compat_cons hΔ hev ih h' rfl hc hw hw' hvs hwv hwv'
  | skip hrest _ =>
    intro p' vs' r' _ _ _ _ _ _ _
    exact .bot_left' (hrest.of_bot rfl)
  | join _ _ hc' ih₁ ih₂ =>
    intro p' vs' r' h' hc hw hw' hvs hwv hwv'
    exact TShape.Compat.join hΔ (ih₁ h' hc hw hw' hvs hwv hwv') (ih₂ h' hc hw hw' hvs hwv hwv')

end TShape.Reach

namespace TShape.Reach
variable {Δ : List VExpr}

/-- A chain after the labels `pre₀` is one from them, for the expected types read after them. -/
theorem shift {dt : List VExpr → VExpr} {pre₀ : List VExpr} {pre p ls vs r}
    (h : Reach Δ (fun x => dt (pre₀ ++ x)) pre p ls vs r) : Reach Δ dt (pre₀ ++ pre) p ls vs r := by
  induction h with
  | nil => exact .nil
  | cons hA hev _ ih => exact .cons hA hev (by simpa using ih)
  | skip _ ih => exact .skip (by simpa using ih)
  | join _ _ hc ih₁ ih₂ => exact .join ih₁ ih₂ hc

end TShape.Reach

/-- Membership in a mapped `Option`, in the form the `Named` proofs use. -/
theorem Option.exists_of_mem_map {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : b ∈ o.map f) : ∃ a ∈ o, b = f a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, by simpa using h.symm⟩

/-! ## The lookup

A lookup in a canonical code's codomain graph at a well-typed query is a
canonical code of the family at that query.  This is the query-based
reading of the entry-based condition; it is a theorem rather than the
definition because the definition has to survive substitution, and an
entry that is dead at one stage can be live at a later one. -/
theorem TShape.WF.lookup {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {A B q : VExpr} {u v : VLevel}
    {f : ShapeFun n} (hw : f.WF Δ A oB (@Shape.WF _ Δ _))
    (hf : ∀ e ∈ f, e.out.WF Δ (B.inst e.tm))
    (hA : Δ ⊢ A : .sort u) (hB : A :: Δ ⊢ B : .sort v) {x : TShape}
    {c : TShape} (h : TEvaluates Δ f A q x c) : c.WF Δ (B.inst q) := by
  have hwo (e) (he : e ∈ f) : e.out.T.WF Δ := (hw.1 e he).2.2.2.forget
  induction h with
  | bot => exact .bot_mem
  | entry e he hlab => exact (hf e he).conv (.inst hΔ hA hB hlab.2.symm)
  | lower hle hz ih => exact ih.mono hΔ hle
  | join hc hy hz ihy ihz => exact ihy.join hΔ hc ihz

/-- **Hereditary typing, with a name when one is asked for.**  The
`Option VExpr` index is the name: at `none` it is hereditary typing
alone, and at `some t` it is that together with "`x` names `t`".  The
index is the last argument and defaults to `none`, so `Named Δ d x` is
hereditary typing and `Named Δ d x t` is that together with the naming.

The index threads through the recursive positions whose name depends on
it: an entry's *output* names the application, so it carries `o.map`.  An entry's *input* does not — it is
named at the entry's own label, which is intrinsic to the shape, so that
premise is at `p.1.tm` whether or not a name is asked for.  That is why
`Named.forget` does not recurse there: at the input there is nothing to
forget. -/
inductive TShape.Named (Δ : List VExpr) :
    TShape → TShape → (o : Option VExpr := none) → Prop where
  | base {o} {d x : TShape} : ¬ d.IsBinder → TShape.HasType Δ x d →
    WF Δ x o → Named Δ d x o
  | pi {o} {n} {A B : VExpr} {d : Shape n} {f : ShapeFun n} {x : TShape}
      {cs : List (Entry TShape × TShape)} :
    HasType Δ x (Shape.T (n := n+1) (ShapeS.forallE A B d f)) →
    x.entries = cs.map (·.1) →
    (∀ p ∈ cs, Named Δ d.T p.1.inp p.1.tm) →
    (∀ p ∈ cs, TEvaluates Δ f A p.1.tm p.1.inp p.2) →
    (∀ p ∈ cs, Named Δ p.2 p.1.out (o.map fun t => VExpr.app t p.1.tm)) →
    Named Δ (Shape.T (n := n+1) (ShapeS.forallE A B d f)) x o
  /-- At an inductive application of a type with one constructor, a constructor
  shape's fields are hereditarily typed at the domains of codes reached from the field code along
  the earlier fields (`qs`, one per field) and named by their labels, which are the name's
  projections. -/
  | ind {o} {n} {s : Name} {ls : List VLevel} {as : List VExpr} {fc : Shape n} {x : TShape}
      {qs : List TShape} :
    HasType Δ x (Shape.T (n := n+1) (.ind s ls as fc)) → WF Δ x o → qs.length = x.fields.length →
    (∀ cn ls' ps d t T c, x.ctorHead = some (cn, ls', ps) → CtorSpec cn d t T c →
      T.ctors = [c] → ∀ (i : Nat) (y q : TShape) (l : VExpr),
      x.fields[i]? = some y → qs[i]? = some q → x.fieldLabels[i]? = some l →
      Reach Δ (c.fieldTy ls' ps) [] fc.T (x.fieldLabels.take i) (x.fields.take i) q ∧
      (y.2 ≠ .bot → q.DomAt Δ (c.fieldTy ls' ps (x.fieldLabels.take i)))) →
    (∀ cn ls' ps d t T c, x.ctorHead = some (cn, ls', ps) → CtorSpec cn d t T c →
      T.ctors = [c] → ∀ (i : Nat) (y q : TShape) (l : VExpr),
      x.fields[i]? = some y → qs[i]? = some q → x.fieldLabels[i]? = some l →
      Named Δ q.dom y l) →
    (∀ t ∈ o, x.ProjNamed Δ t) →
    Named Δ (Shape.T (n := n+1) (ShapeS.ind s ls as fc)) x o

/-- **The extraction**: the subject is well formed *at the index*.  At a
`lam` the naming half is `True`, so it is the subject's own
well-formedness; at every other head the `base` clause carries it.

This is where the index pays off twice: the premise and the conclusion are
the same proposition, with no `∀ t ∈ o` on either side. -/
theorem TShape.Named.wf {Δ : List VExpr} {o} {d x : TShape}
    (h : d.Named Δ x o) : x.WF Δ o := by
  cases h with
  | base _ _ hc => exact hc
  | ind _ hc _ => exact hc
  | @pi _ _ _ _ _ _ _ _ hty =>
    -- the subject's head is a `lam` or `⊥`, and at those the clause does
    -- not mention the index at all
    have hty' := hty
    cases hty' <;> first | exact WF.bot | exact (HasType.wf hty).1

theorem TShape.Named.hasType {Δ : List VExpr} {o} {d x : TShape}
    (h : d.Named Δ x o) : x.HasType Δ d := by cases h <;> assumption

@[simp] theorem TShape.entries_bot {n} : (Shape.T (n := n) .bot).entries = [] := by
  cases n <;> rfl

theorem TShape.Named.bot {Δ : List VExpr} {o} {d : TShape} {n}
    (h : (Shape.T (n := n) .bot).HasType Δ d) :
    d.Named Δ (Shape.T (n := n) .bot) o := by
  obtain ⟨m, c⟩ := d
  cases m with | zero => exact .base (fun h => h) h (by cases n <;> trivial) | succ m
  match c with
  | .forallE .. => exact .pi (cs := []) h (by simp) (by simp) (by simp) (by simp)
  | .ind .. =>
    have hh : (Shape.T (n := n) .bot).ctorHead = none := by cases n <;> rfl
    exact .ind (qs := []) h (by cases n <;> trivial) (by cases n <;> rfl) (fun _ _ _ _ _ _ _ he => nomatch hh.symm.trans he)
      (fun _ _ _ _ _ _ _ he => nomatch hh.symm.trans he) (fun _ _ => .of_ctorHead hh)
  | .bot | .sort _ | .lam .. | .ctor .. | .quot .. | .qmk .. =>
    exact .base (fun h => h) h (by cases n <;> trivial)

/-- At a type without exactly one constructor, a constructor shape typed there is
`Named` there: nothing more is asked of its fields. -/
theorem TShape.Named.of_not_struct {Δ : List VExpr} {o} {n} {s : Name} {ls : List VLevel}
    {as : List VExpr} {fc : Shape n} {x : TShape}
    (hty : x.HasType Δ (Shape.T (n := n+1) (.ind s ls as fc))) {d t T} (hT : IndSpec s d t T)
    (hns : ¬∃ c, T.ctors = [c]) (hw : x.WF Δ o) :
    (Shape.T (n := n+1) (.ind s ls as fc)).Named Δ x o := by
  refine .ind (qs := x.fields.map fun _ => TShape.bot) hty hw (by simp) ?_ ?_ (fun _ _ => ?_)
  all_goals
    intro cn ls' ps d' t' T' c' he hcs h1
    exfalso
    cases hty with
    | bot =>
      rename_i k _
      have hb : (Shape.T (n := k) .bot).ctorHead = none := by cases k <;> rfl
      rw [hb] at he; cases he
    | ctor _ _ _ hc hn _ _ =>
      simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcs
      obtain ⟨-, -, rfl⟩ := hT.unique (hn ▸ hc.1.ind)
      exact hns ⟨_, h1⟩

/-- The same, for a subject that is `⊥` only up to its level. -/
theorem TShape.Named.bot_subject {Δ : List VExpr} {o} {d x : TShape} (hx : x.2 = .bot)
    (h : x.HasType Δ d) : d.Named Δ x o := by
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => cases s with | bot => exact .bot h | sort r => cases hx
  | succ n
  cases s <;> first | exact bot (n := n+1) h | exact absurd hx (by simp [Shape.bot])

@[simp] theorem TShape.entries_subst {x : TShape} {τ : Subst} :
    (x.subst τ).entries = x.entries.map
      (fun e => ⟨e.tm.subst τ, e.inp.subst τ, e.out.subst τ⟩) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> simp [entries, subst, Shape.graph, Shape.subst, ShapeFun.subst,
    List.map_map, Function.comp_def, Shape.T]

@[simp] theorem TShape.ctorHead_subst {x : TShape} {τ : Subst} :
    (x.subst τ).ctorHead = x.ctorHead.map fun h => (h.1, h.2.1, h.2.2.map (·.subst τ)) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> rfl

@[simp] theorem TShape.fields_subst {x : TShape} {τ : Subst} :
    (x.subst τ).fields = x.fields.map (·.subst τ) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> first | rfl |
    (show List.map _ _ = List.map _ (List.map _ _); rw [List.map_map, List.map_map]; rfl)

@[simp] theorem TShape.fieldLabels_subst {x : TShape} {τ : Subst} :
    (x.subst τ).fieldLabels = x.fieldLabels.map (·.subst τ) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> rfl

@[simp] theorem TShape.dom_subst {x : TShape} {τ : Subst} : (x.subst τ).dom = x.dom.subst τ := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> rfl

theorem TShape.DomAt.subst {Δ Θ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ) (W : SubstEq Θ τ τ Δ)
    {T : VExpr} {x : TShape} (h : x.DomAt Δ T) : (x.subst τ).DomAt Θ (T.subst τ) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => trivial | succ n
  cases s <;> first | trivial | exact TyEq.subst hΘ W h

theorem _root_.Lean4Lean.VConstructor.fieldTy_subst (c : VConstructor) (ls : List VLevel)
    (ps pre : List VExpr) (τ : Subst) :
    (c.fieldTy ls ps pre).subst τ = c.fieldTy ls (ps.map (·.subst τ)) (pre.map (·.subst τ)) := by
  simp only [VConstructor.fieldTy, VExpr.subst_subst, VExpr.Subst.consList_comp,
    VExpr.Subst.dflt_comp, List.map_append, List.length_map]

theorem TShape.IsBinder.subst {d : TShape} {τ : Subst} (h : ¬ d.IsBinder) :
    ¬ (d.subst τ).IsBinder := by
  obtain ⟨n, c⟩ := d
  cases n <;> cases c <;> first | exact h | exact fun x => x

theorem EqUpToLevels.subst_closed {U : Nat} : ∀ {e e' : VExpr} {k : Nat} {σ σ' : Subst},
    VEnv.EqUpToLevels U e e' → e.ClosedN k →
    (∀ i < k, VEnv.EqUpToLevels U (σ i) (σ' i)) → VEnv.EqUpToLevels U (e.subst σ) (e'.subst σ')
  | _, _, _, _, _, .bvar, h, hσ => hσ _ h
  | _, _, _, _, _, .const h1 h2 h3, _, _ => .const h1 h2 h3
  | _, _, _, _, _, .sort h1 h2 h3, _, _ => .sort h1 h2 h3
  | _, _, _, _, _, .app h1 h2, ⟨c1, c2⟩, hσ => .app (subst_closed h1 c1 hσ) (subst_closed h2 c2 hσ)
  | _, _, _, _, _, .lam h1 h2, ⟨c1, c2⟩, hσ =>
    .lam (subst_closed h1 c1 hσ) (subst_closed h2 c2 fun i hi => by
      cases i with
      | zero => exact .bvar
      | succ i => exact (hσ i (by omega)).weakN)
  | _, _, _, _, _, .forallE h1 h2, ⟨c1, c2⟩, hσ =>
    .forallE (subst_closed h1 c1 hσ) (subst_closed h2 c2 fun i hi => by
      cases i with
      | zero => exact .bvar
      | succ i => exact (hσ i (by omega)).weakN)
  | _, _, _, _, _, .proj h, c, hσ => .proj (subst_closed h c hσ)

theorem SubstEq.levelWF_lt {Θ : List VExpr} (hΘ : ⊢ Θ) {Γ : List VExpr} {σ σ' : Subst}
    (W : SubstEq Θ σ σ' Γ) : ∀ i < Γ.length,
      (σ i).LevelWF LModel.U ∧ (σ' i).LevelWF LModel.U := by
  induction W with
  | nil => intro i h; exact absurd h (Nat.not_lt_zero i)
  | cons _ _ hh ih =>
    intro i h
    cases i with
    | zero =>
      have := hh.levelWF (VEnv.CtxStrong.strong henv hΘ).levelWF
      exact ⟨this.1, this.2.1⟩
    | succ i => exact ih i (by simpa using h)

theorem SubstEq.eqUpToLevels {Θ Γ : List VExpr} {σ σ' : Subst} (hΘ : ⊢ Θ)
    (W : SubstEq Θ σ σ' Γ) {e e' : VExpr} (he : VEnv.EqUpToLevels LModel.U e e')
    (hc : e.ClosedN Γ.length) : VEnv.EqUpToLevels LModel.U (e.subst σ) (e'.subst σ) :=
  EqUpToLevels.subst_closed he hc fun i hi => .of_levelWF (W.levelWF_lt hΘ i hi).1


theorem TShape.ProjNamed.subst {Δ Θ₀ : List VExpr} {τ₀ : Subst} (_hΘ₀ : ⊢ Θ₀)
    (W₀ : SubstEq Θ₀ τ₀ τ₀ Δ) {x : TShape} {t : VExpr} (h : x.ProjNamed Δ t) :
    (x.subst τ₀).ProjNamed Θ₀ (t.subst τ₀) := by
  intro cn ls ps d t₁ T c he hc h1 Θ τ hΘ W k l hl hP
  simp only [ctorHead_subst, Option.map_eq_some_iff, Prod.mk.injEq] at he
  obtain ⟨⟨cn₀, ls₀, ps₀⟩, he₀, rfl, rfl, rfl⟩ := he
  simp only [fieldLabels_subst, List.getElem?_map, Option.map_eq_some_iff] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  have W' := SubstEq.comp hΘ W W₀
  have H := h cn₀ ls₀ ps₀ d t₁ T c he₀ hc h1 Θ (τ₀.comp τ) hΘ W' k l₀ hl₀ hP
  rw [← VExpr.subst_subst, ← VExpr.subst_subst, ← VExpr.subst_subst, c.fieldTy_subst] at H
  simpa [fieldLabels_subst, List.map_take, VExpr.subst] using H

/-- A constructor shape's projections are named by any constructor application label-equal to
its own label. -/
theorem TShape.ProjNamed.of_label {Δ : List VExpr} {k : Nat} {cn : Name} {ls ls' : List VLevel}
    {ps fl ps' fl' : List VExpr} {fv : List (Shape k)}
    (hl : CtorLabelEq Δ cn ls ps fl cn ls' ps' fl') :
    (Shape.T (n := k+1) (.ctor cn ls ps fl fv)).ProjNamed Δ (.appN (.const cn ls') (ps' ++ fl')) := by
  intro cn₁ ls₁ ps₁ d t₀ T c he hc h1 Θ τ hΘ W j l hl' hP
  simp only [ctorHead, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only [fieldLabels] at hl' ⊢
  have hlτ := hl.subst hΘ W
  obtain ⟨-, -, d', t', T', c', hc', -, -, -, -, -, hfl, -, -⟩ := hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  obtain ⟨f, hf⟩ : ∃ f, c.fields[j]? = some f :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hl').1; omega)⟩
  have H := hc.labelProj h1 hΘ hlτ j f (l.subst τ) hf (by simp [List.getElem?_map, hl']) hP
  rw [c.fieldTy_subst]
  simpa [VExpr.subst, VExpr.subst_appN, List.map_take] using H

/-- The projections' naming moves along a definitional equality at an application of the type
former whose levels and parameters are the shape's. -/
theorem TShape.ProjNamed.defeq {Δ : List VExpr} {x : TShape} {t t' : VExpr}
    (h : x.ProjNamed Δ t) (hx : x.WF Δ)
    (ht : ∀ cn ls ps d t₀ T c, x.ctorHead = some (cn, ls, ps) → CtorSpec cn d t₀ T c →
      T.ctors = [c] → x.fieldLabels ≠ [] → ∃ ls₂ as₂, List.Forall₂ (· ≈ ·) ls ls₂ ∧
        (∀ l ∈ ls₂, l.WF LModel.U) ∧ as₂.length = d.params.length + T.indices.length ∧
        SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList (as₂.take d.params.length))
          (d.params.map (·.instL ls)).reverse ∧
        Δ ⊢ t ≡ t' : VExpr.appN (.const T.name ls₂) as₂) : x.ProjNamed Δ t' := by
  intro cn₁ ls ps d t₀ T c he hc h1 Θ τ hΘ W k l hl hP
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> cases he | succ n
  cases s with
  | ctor cn ls₀ ps₀ fl fv => ?_
  | _ => cases he
  simp only [ctorHead, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, hls₀, hps₀⟩ := he
  subst ls₀ ps₀
  simp only [fieldLabels] at hl h ht ⊢
  have hne : fl ≠ [] := fun e => by simp [e] at hl
  have hcl := hx.1
  obtain ⟨-, -, d', t', T', c', hc', hls, -, hlen, hp, -, hfl, -, Wf⟩ := hcl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  obtain ⟨ls₂, as₂, hl₂, hls₂, has₂, Wp₂, Ht⟩ := ht _ _ _ d t₀ T c rfl hc h1 hne
  -- the shape's label against the type's parameters
  have hte : ctorTele d c ls = ((c.fields.map (·.type)).map (·.instL ls)).reverse ++
      (d.params.map (·.instL ls)).reverse := by
    simp [ctorTele, ctorArgTys, List.map_append, List.reverse_append]
  have Wmix : SubstEq Δ (Subst.dflt.consList (ps ++ fl))
      (Subst.dflt.consList (as₂.take d.params.length ++ fl)) (ctorTele d c ls) := by
    rw [hte, Subst.consList_append, Subst.consList_append]
    rw [hte, Subst.consList_append] at Wf
    exact SubstEq.splice Wp₂ (by simpa using hfl) Wf
  have hlab : CtorLabelEq Δ cn ls ps fl cn ls₂ (as₂.take d.params.length) fl :=
    ⟨rfl, hl₂, d, t₀, T, c, hc, hls, hls₂, hlen, hp, by simp [has₂], hfl, hfl, Wmix⟩
  have hlτ := hlab.subst hΘ W
  have hlen₂ : ls₂.length = d.uvars := (Lean4Lean.List.Forall₂.length_eq hl₂).symm.trans hlen
  have Hτ := Ht.subst henv W hΘ
  rw [VExpr.subst_appN, ← List.take_append_drop d.params.length as₂, List.map_append] at Hτ
  simp only [VExpr.subst] at Hτ
  have Wp : SubstEq Θ (Subst.dflt.consList ((as₂.take d.params.length).map (·.subst τ)))
      (Subst.dflt.consList ((as₂.take d.params.length).map (·.subst τ)))
      (d.params.map (·.instL ls₂)).reverse := (hlτ.symm hΘ).refl_l.params hc
  have hk : k < c.fields.length := by have := (List.getElem?_eq_some_iff.1 hl).1; omega
  have hL : ∀ j ≤ k, ∃ l', (fl.map (·.subst τ))[j]? = some l' ∧
      Θ ⊢ .proj T.name j (t.subst τ) ≡ l' :
        c.fieldTy ls₂ ((as₂.take d.params.length).map (·.subst τ)) ((fl.map (·.subst τ)).take j) := by
    intro j hj
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, fl[j]? = some l₀ :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hl).1; omega)⟩
    have := h _ _ _ d t₀ T c rfl hc h1 Θ τ hΘ W j l₀ hl₀ fun i hi => hP i (by omega)
    rw [c.fieldTy_subst] at this
    have hl₀τ : (fl.map (·.subst τ))[j]? = some (l₀.subst τ) := by simp [List.getElem?_map, hl₀]
    refine ⟨l₀.subst τ, hl₀τ, (hlτ.field hΘ hc hl₀τ hl₀τ).1.defeqDF ?_⟩
    simpa [List.map_take, VExpr.subst, fieldLabels] using this
  obtain ⟨l', hl', H⟩ := hc.1.ind.projLabel_congr h1 hls₂ hlen₂ hΘ (by simp [has₂])
    (by simp [has₂]) Wp Hτ hk (fun j hj => (hP j hj).congr hl₂) hL
  simp only [List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hl'
  subst hl'
  rw [c.fieldTy_subst]
  have hlτ' : (fl.map (·.subst τ))[k]? = some (l.subst τ) := by simp [List.getElem?_map, hl]
  have := (hlτ.field hΘ hc hlτ' hlτ').1.symm.defeqDF H
  simpa [List.map_take, VExpr.subst] using this

/-- It transports along a typed substitution, like `HasType`, carrying
the index along with it. -/
theorem TShape.Named.subst {Δ Θ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ)
    (W : SubstEq Θ τ τ Δ) {o} {d x : TShape} (h : d.Named Δ x o) :
    (d.subst τ).Named Θ (x.subst τ) (o.map (·.subst τ)) := by
  induction h with
  | @base o d' x' hnb hty hc =>
    exact .base (IsBinder.subst hnb) (hty.subst hΘ W) (hc.subst hΘ W)
  | @pi o n A B d f x cs hty hent _ hev _ ihin ihout =>
    refine .pi (cs := cs.map fun p =>
        (⟨p.1.tm.subst τ, p.1.inp.subst τ, p.1.out.subst τ⟩, p.2.subst τ)) ?_ ?_ ?_ ?_ ?_
    · simpa [Shape.subst, TShape.subst] using hty.subst hΘ W
    · simp [entries_subst, hent, List.map_map, Function.comp_def]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      cases o <;> simpa using ihin q hq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hev q hq).subst hΘ W
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      cases o <;> simpa [VExpr.subst] using ihout q hq
  | @ind o n s ls as fc x qs hty hc hlen hreach _ hpn ihnamed =>
    refine .ind (qs := qs.map (·.subst τ)) (hty.subst hΘ W) (hc.subst hΘ W)
      (by simp [fields_subst, hlen]) ?_ ?_ ?_
    rotate_left 2
    · intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.1 ht
      exact (hpn t₀ ht₀).subst hΘ W
    · intro cn ls' ps d t T c he hcs h1 i y q l hy hq hl
      simp only [ctorHead_subst, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨⟨cn₀, ls₀, ps₀⟩, he₀, rfl, rfl, rfl⟩ := he
      simp only [fields_subst, fieldLabels_subst, List.getElem?_map, Option.map_eq_some_iff] at hy hq hl
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      obtain ⟨l₀, hl₀, rfl⟩ := hl
      obtain ⟨hR, hD⟩ := hreach cn₀ ls₀ ps₀ d t T c he₀ hcs h1 i y₀ q₀ l₀ hy₀ hq₀ hl₀
      refine ⟨?_, fun hb => ?_⟩
      · have := hR.subst hΘ W (dt' := c.fieldTy ls₀ (ps₀.map (·.subst τ)))
          (fun pre => c.fieldTy_subst ls₀ ps₀ pre τ)
        simpa [List.map_take] using this
      · have := (hD fun h => hb (by
          show y₀.2.subst τ = _; rw [h]; exact Shape.subst_bot)).subst hΘ W
        rw [c.fieldTy_subst] at this
        simpa [List.map_take] using this
    · intro cn ls' ps d t T c he hcs h1 i y q l hy hq hl
      simp only [ctorHead_subst, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨⟨cn₀, ls₀, ps₀⟩, he₀, rfl, rfl, rfl⟩ := he
      simp only [fields_subst, fieldLabels_subst, List.getElem?_map, Option.map_eq_some_iff] at hy hq hl
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      obtain ⟨l₀, hl₀, rfl⟩ := hl
      have := ihnamed cn₀ ls₀ ps₀ d t T c he₀ hcs h1 i y₀ q₀ l₀ hy₀ hq₀ hl₀
      simpa using this

theorem TShape.entries_lift {x : TShape} {k} (hk : x.1 ≤ k + 1) :
    (x.lift (k+1)).entries = x.entries.map
      (fun e => ⟨e.tm, e.inp.lift k, e.out.lift k⟩) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> simp [entries, lift, Shape.graph, Shape.lift, ShapeFun.lift,
    List.map_map, Function.comp_def, Shape.T]

theorem TShape.entries_level {x : TShape} {e : Entry TShape} (he : e ∈ x.entries) :
    e.inp.1 + 1 = x.1 ∧ e.out.1 + 1 = x.1 := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => simp [entries] at he | succ n
  simp only [entries, List.mem_map] at he
  obtain ⟨e₀, _, rfl⟩ := he
  exact ⟨rfl, rfl⟩

theorem TShape.ctorHead_lift {x : TShape} {k} (hk : x.1 ≤ k + 1) :
    (x.lift (k+1)).ctorHead = x.ctorHead := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> rfl

theorem TShape.fields_lift {x : TShape} {k} (hk : x.1 ≤ k + 1) :
    (x.lift (k+1)).fields = x.fields.map (·.lift k) := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> first | rfl |
    (show List.map _ _ = List.map _ (List.map _ _); rw [List.map_map, List.map_map]; rfl)

theorem TShape.fieldLabels_lift {x : TShape} {k} (hk : x.1 ≤ k + 1) :
    (x.lift (k+1)).fieldLabels = x.fieldLabels := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> rfl | succ n
  cases s <;> rfl

theorem TShape.ctorHead_lift_zero {x : TShape} : (x.lift 0).ctorHead = none := rfl

theorem Forall₂.map_self {α : Type _} {R : α → α → Prop} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, R a (f a)) → List.Forall₂ R l (l.map f)
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (map_self fun a ha => h a (.tail _ ha))

theorem Forall₂.map_left_self {α : Type _} {R : α → α → Prop} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, R (f a) a) → List.Forall₂ R (l.map f) l
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (map_left_self fun a ha => h a (.tail _ ha))

theorem TShape.fields_wf {Δ : List VExpr} {x : TShape} (hw : x.WF Δ) :
    ∀ y ∈ x.fields, y.WF Δ ∧ y.1 + 1 = x.1 := by
  obtain ⟨n, s⟩ := x
  cases n with | zero => cases s <;> simp [fields] | succ n
  cases s with
  | ctor cn ls ps fl fv =>
    intro y hy
    simp only [fields, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨hw.2.2.1 z hz, rfl⟩
  | _ => simp [fields]

/-- `Named` survives lifting the subject: its entries lift with it, one
level down, and a lifted query reads the same codes. -/
theorem TShape.Named.lift_subject {Δ : List VExpr} (hΔ : ⊢ Δ) {o} {d x : TShape}
    (h : d.Named Δ x o) {k} (hk : x.1 ≤ k) : d.Named Δ (x.lift k) o := by
  induction h generalizing k with
  | base hnb hty hc => exact .base hnb (hty.lift_subject hΔ hk) ((Shape.lift_wf hk).2 hc)
  | @pi o n A B d f x cs hty hent hin hev hout ihin ihout =>
    match k, hk with
    | 0, hk =>
      exact .pi (cs := []) (hty.lift_subject hΔ hk) rfl (by simp) (by simp) (by simp)
    | k+1, hk =>
      refine .pi (cs := cs.map fun p =>
          (⟨p.1.tm, p.1.inp.lift k, p.1.out.lift k⟩, p.2))
        (hty.lift_subject hΔ hk) ?_ ?_ ?_ ?_
      · simp [entries_lift hk, hent, List.map_map, Function.comp_def]
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        refine ihin q hq ?_
        have := entries_level (x := x) (e := q.1)
          (by rw [hent]; exact List.mem_map_of_mem hq)
        omega
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        refine (hev q hq).mono_inp hΔ ?_
        refine .le_lift hΔ ?_ (hasType (hin q hq)).wf.1
        have := entries_level (x := x) (e := q.1)
          (by rw [hent]; exact List.mem_map_of_mem hq)
        omega
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        refine ihout q hq ?_
        have := entries_level (x := x) (e := q.1)
          (by rw [hent]; exact List.mem_map_of_mem hq)
        omega
  | @ind o n s ls as fc x qs hty hc hlen hreach hnamed hpn ihnamed =>
    refine .ind (qs := qs) (hty.lift_subject hΔ hk) ((Shape.lift_wf hk).2 hc) ?_ ?_ ?_ ?_
    rotate_left 3
    · intro t ht
      match k, hk with
      | 0, hk => exact .of_ctorHead ctorHead_lift_zero
      | k+1, hk => exact (hpn t ht).congr (ctorHead_lift hk) (fieldLabels_lift hk)
    · match k, hk with
      | 0, hk =>
        obtain ⟨n, s⟩ := x
        cases n with | zero => cases s <;> exact hlen | succ n => cases hk
      | k+1, hk => rw [fields_lift hk, List.length_map]; exact hlen
    · match k, hk with
      | 0, hk => intro _ _ _ _ _ _ _ he; rw [ctorHead_lift_zero] at he; cases he
      | k+1, hk =>
        intro cn ls' ps d t T c he hcs h1 i y q l hy hq hl
        rw [ctorHead_lift hk] at he
        rw [fields_lift hk, List.getElem?_map] at hy
        rw [fieldLabels_lift hk] at hl ⊢
        obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
        obtain ⟨hR, hD⟩ := hreach cn ls' ps d t T c he hcs h1 i y₀ q l hy₀ hq hl
        refine ⟨hR.mono_inp hΔ ?_, fun hb => hD fun h => hb (by
          show Shape.lift k y₀.2 = _; rw [h]; exact Shape.lift_bot)⟩
        rw [fields_lift hk, ← List.map_take]
        refine Forall₂.map_self fun z hz => ?_
        obtain ⟨hzw, hzl⟩ := fields_wf hc.forget z (List.mem_of_mem_take hz)
        exact .le_lift hΔ (by omega) hzw
    · match k, hk with
      | 0, hk => intro _ _ _ _ _ _ _ he; rw [ctorHead_lift_zero] at he; cases he
      | k+1, hk =>
        intro cn ls' ps d t T c he hcs h1 i y q l hy hq hl
        rw [ctorHead_lift hk] at he
        rw [fields_lift hk, List.getElem?_map] at hy
        rw [fieldLabels_lift hk] at hl
        obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
        refine ihnamed cn ls' ps d t T c he hcs h1 i y₀ q l hy₀ hq hl ?_
        obtain ⟨-, hzl⟩ := fields_wf hc.forget y₀ (List.mem_of_getElem? hy₀)
        omega

/-- A code below a binder code is a binder code, or `⊥`: the order pins
the head.  This is what lets `Named`'s `base` clause stay disjoint from the
other two under `mono_r`. -/
theorem TShape.IsBinder.of_le {Δ : List VExpr} {d d' : TShape}
    (hle : d.LE Δ d') (hb : d'.IsBinder) (hnb : d.2 ≠ .bot) : d.IsBinder := by
  obtain ⟨n, s⟩ := d
  obtain ⟨k, s'⟩ := d'
  cases k with | zero => cases s' <;> cases hb | succ k
  obtain ⟨M, hkM, hnM, h2⟩ := hle.at_succ
  cases n with
  | zero =>
    cases s with
    | bot => cases hnb rfl
    | sort r =>
      match s' with
      | .forallE .. | .ind .. => cases h2
      | .bot | .sort _
      | .lam .. | .ctor .. => cases hb
  | succ n
  match s, s' with
  | .forallE .., .forallE .. => exact trivial
  | .ind .., .ind .. => exact trivial
  | .bot, _ => cases hnb rfl
  | .sort _, .forallE .. | .lam .., .forallE .. | .ind .., .forallE .. | .ctor .., .forallE ..
  | .sort _, .ind .. | .lam .., .ind .. | .forallE .., .ind .. | .ctor .., .ind .. => cases h2
  | _, .bot | _, .sort _
  | _, .lam .. | _, .ctor .. => cases hb

/-- Above an inductive application there is only one, at an equal label and a bigger field
code. -/
theorem TShape.ind_le' {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {s : Name} {ls : List VLevel}
    {as : List VExpr} {fc : Shape n} {d' : TShape}
    (h : (Shape.T (n := n+1) (.ind s ls as fc)).LE Δ d') :
    ∃ k ls' as' fc', d' = Shape.T (n := k+1) (.ind s ls' as' fc') ∧
      IndLabelEq Δ s ls as s ls' as' ∧ fc.T.LE Δ fc'.T := by
  obtain ⟨k, s'⟩ := d'
  obtain ⟨M, hnM, hkM, h2⟩ := h.src_succ
  cases k with | zero => cases s' <;> cases h2 | succ k
  cases s' with
  | ind s₂ ls' as' fc' =>
    have hl : IndLabelEq Δ s ls as s₂ ls' as' := h2.1
    cases hl.1
    exact ⟨k, ls', as', fc', rfl, hl,
      (TShape.LE.def hΔ hnM (Nat.le_of_succ_le_succ hkM)).2 h2.2⟩
  | _ => cases h2

/-- A chain along at least one field moves to a bigger code, reaching the same one. -/
theorem TShape.Reach.mono_code {Δ : List VExpr} (hΔ : ⊢ Δ) {dt : List VExpr → VExpr}
    {pre p ls vs r} (h : Reach Δ dt pre p ls vs r) (hne : ls ≠ []) {p' : TShape}
    (hle : p.LE Δ p') (hw' : p'.WF Δ) : Reach Δ dt pre p' ls vs r := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons pre n A B d g l v q ls vs r hA hev hrest _ =>
    obtain ⟨k, s'⟩ := p'
    obtain ⟨M, _, _, h2⟩ := hle.src_succ
    cases k with | zero => cases s' <;> cases h2 | succ k
    cases s' with | forallE A' B' d' g' => ?_ | _ => cases h2
    obtain ⟨hPi, _, hcov⟩ := hle.forallE_decomp hΔ hw' fun e he => .refl hw'.2.2.2.1 e he
    exact .cons (hPi.1.symm.trans hA) ((hev.trans hΔ hcov).retype hPi.1) hrest
  | skip hrest _ => exact .skip hrest
  | join _ _ hc ih₁ ih₂ => exact .join (ih₁ hne hle) (ih₂ hne hle) hc

/-- A chain along no field stays at its code. -/
theorem TShape.Reach.nil_eq {Δ : List VExpr} {dt : List VExpr → VExpr} {pre p vs r}
    (h : Reach Δ dt pre p [] vs r) : r = p := by
  cases h; rfl

/-- The domain grows with the code. -/
theorem TShape.dom_mono {Δ : List VExpr} (hΔ : ⊢ Δ) {p p' : TShape} (h : p.LE Δ p')
    (hp' : p'.HasType Δ .type) : p.dom.LE Δ p'.dom ∧ p'.dom.HasType Δ .type := by
  have hp'd : p'.dom.HasType Δ .type := by
    obtain ⟨k, s'⟩ := p'
    cases k with | zero => exact .bot (.sort rfl) | succ k
    cases s' with
    | forallE A' B' d' g' => exact (hp'.forallE_inv rfl).1
    | _ => exact .bot (.sort rfl)
  refine ⟨?_, hp'd⟩
  obtain ⟨n, s⟩ := p
  cases n with | zero => exact TShape.bot_le' rfl | succ n
  cases s with
  | forallE A B d g =>
    obtain ⟨k, s'⟩ := p'
    obtain ⟨M, _, _, h2⟩ := h.src_succ
    cases k with | zero => cases s' <;> cases h2 | succ k
    cases s' with | forallE A' B' d' g' => exact h.forallE_dom hΔ | _ => cases h2
  | _ => exact TShape.bot_le' rfl

/-- A domain label moves up the order. -/
theorem TShape.DomAt.of_le {Δ : List VExpr} {T : VExpr} {n} {A B : VExpr} {d : Shape n}
    {g : ShapeFun n} {p' : TShape} (h : (Shape.T (n := n+1) (.forallE A B d g)).LE Δ p')
    (hd : TyEq Δ A T) : p'.DomAt Δ T := by
  obtain ⟨k, s'⟩ := p'
  obtain ⟨M, _, _, h2⟩ := h.src_succ
  cases k with | zero => cases s' <;> cases h2 | succ k
  cases s' with | forallE A' B' d' g' => exact h2.1.1.symm.trans hd | _ => cases h2

/-- A code with an informative domain is a Π. -/
theorem TShape.isPi_of_dom {p : TShape} (h : p.dom.2 ≠ .bot) :
    ∃ n A B d g, p = Shape.T (n := n+1) (.forallE A B d g) := by
  obtain ⟨n, s⟩ := p
  cases n with | zero => exact absurd rfl h | succ n
  cases s with
  | forallE A B d g => exact ⟨n, A, B, d, g, rfl⟩
  | _ => exact absurd rfl h

/-- **`Named` grows with the code.**  The Π order is covariant in the
domain, so the hereditary conditions move up with them; where the
head changes the smaller code is `⊥`, and then the subject is too. -/
theorem TShape.Named.mono_r {Δ : List VExpr} (hΔ : ⊢ Δ) {o} {d x : TShape}
    (h : d.Named Δ x o) {d' : TShape} (hle : d.LE Δ d')
    (hty : d'.HasType Δ .type) : d'.Named Δ x o := by
  induction h generalizing d' with
  | @base o d x hnb hty0 hc =>
    -- the split is on `IsBot`, which is decidable, rather than on equality
    -- with `⊥`, which would need `Classical.em`; for a well-formed shape the
    -- two agree
    by_cases hb : d.2.IsBot
    · refine .bot_subject ?_ (hty0.mono_r hΔ _ hle hty)
      exact HasType.bot_r hΔ (hty0.wf.2.eq_bot_of_isBot hb) hty0
    · refine .base (fun hbind => ?_) (hty0.mono_r hΔ _ hle hty) hc
      exact hnb (hbind.of_le hle fun he => hb (by rw [he]; cases d.1 <;> trivial))
  | @pi o n A B d f x cs hty0 hent hin hev hout ihin ihout =>
    obtain ⟨k, s⟩ := d'
    obtain ⟨M, _, _, h2⟩ := hle.src_succ
    cases k with | zero => cases s <;> cases h2 | succ k
    cases s with | forallE A' B' d₂ f₂ => ?_ | _ => cases h2
    obtain ⟨hd₂, hf₂, hw₂⟩ := hty.forallE_inv rfl
    have hdle := hle.forallE_dom hΔ
    refine .pi (cs := cs) (hty0.mono_r hΔ _ hle hty) hent
      (fun p hp => ihin p hp hdle hd₂) (fun p hp => ?_) (fun p hp => hout p hp)
    -- the codes are lookups in the bigger graph
    obtain ⟨hPi, _, hcov⟩ := hle.forallE_decomp hΔ hw₂ fun e he => .refl hw₂.2.2.2.1 e he
    exact ((hev p hp).trans hΔ hcov).retype hPi.1
  | @ind o n s ls as fc x qs hty0 hc hlen hreach hnamed hpn ihnamed =>
    obtain ⟨k, ls₂, as₂, fc₂, rfl, hl, hfc⟩ := TShape.ind_le' hΔ hle
    obtain ⟨-, -, hfc₂⟩ := hty.ind_inv rfl
    have hw₂ : fc₂.T.WF Δ := hfc₂.wf.1
    cases qs with
    | nil =>
      refine .ind (qs := []) (hty0.mono_r hΔ _ hle hty) hc hlen ?_ ?_ hpn
      · intro _ _ _ _ _ _ _ _ _ _ i _ _ _ _ hq; cases hq
      · intro _ _ _ _ _ _ _ _ _ _ i _ _ _ _ hq; cases hq
    | cons q₀ t =>
      refine .ind (qs := fc₂.T :: t) (hty0.mono_r hΔ _ hle hty) hc hlen ?_ ?_ hpn
      · intro cn ls' ps d t' T c he hcs h1 i y q l hy hq hl'
        cases i with
        | zero =>
          cases hq
          obtain ⟨hR, hD⟩ := hreach cn ls' ps d t' T c he hcs h1 0 y q₀ l hy rfl hl'
          rw [List.take_zero] at hR ⊢
          cases hR.nil_eq
          refine ⟨.nil, fun hb => ?_⟩
          have hN := hnamed cn ls' ps d t' T c he hcs h1 0 y _ l hy rfl hl'
          obtain ⟨_, A, B, d₀, g₀, he₀⟩ := TShape.isPi_of_dom (p := fc.T) fun h =>
            hb (hN.hasType.bot_r hΔ h)
          have hD' := hD hb
          rw [List.take_zero] at hD'
          obtain ⟨n', fc'⟩ := fc.T; cases he₀
          exact TShape.DomAt.of_le hfc hD'
        | succ j =>
          obtain ⟨hR, hD⟩ := hreach cn ls' ps d t' T c he hcs h1 (j+1) y q l hy hq hl'
          refine ⟨hR.mono_code hΔ ?_ hfc hw₂, hD⟩
          have := (List.getElem?_eq_some_iff.1 hl').1
          intro h0; rw [List.take_eq_nil_iff] at h0
          rcases h0 with h0 | h0
          · omega
          · simp [h0] at this
      · intro cn ls' ps d t' T c he hcs h1 i y q l hy hq hl'
        cases i with
        | zero =>
          cases hq
          obtain ⟨hR, -⟩ := hreach cn ls' ps d t' T c he hcs h1 0 y q₀ l hy rfl hl'
          rw [List.take_zero] at hR
          cases hR.nil_eq
          obtain ⟨hdl, hdt⟩ := TShape.dom_mono hΔ hfc hfc₂
          exact ihnamed cn ls' ps d t' T c he hcs h1 0 y _ l hy rfl hl' hdl hdt
        | succ j => exact hnamed cn ls' ps d t' T c he hcs h1 (j+1) y q l hy hq hl'

/-- A code typed at a sort is hereditarily typed there: a sort filters. -/
theorem TShape.Named.of_isType {Δ : List VExpr} {x : TShape}
    (h : x.HasType Δ .type) : TShape.type.Named Δ x :=
  .base (fun h => h) h (HasType.wf h).1

theorem Shape.graph_join {n} {x y : Shape (n+1)} :
    (x.join y).graph = x.graph ++ y.graph ∨ (x.join y).graph = x.graph ∨
      (x.join y).graph = y.graph := by
  cases x <;> cases y <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem TShape.entries_join {n} {x y : Shape (n+1)} :
    (Shape.T (x.join y)).entries = (Shape.T x).entries ++ (Shape.T y).entries ∨
      (Shape.T (x.join y)).entries = (Shape.T x).entries ∨
      (Shape.T (x.join y)).entries = (Shape.T y).entries := by
  rcases Shape.graph_join (x := x) (y := y) with h | h | h <;>
    simp [entries, h]

/-- **Forgetting the name**: the index-free half of the merged notion,
which is what a consumer that does not care about the name wants.  One
induction, dropping the naming at every clause. -/
theorem TShape.Named.forget {Δ : List VExpr} {o} {d x : TShape}
    (h : d.Named Δ x o) : d.Named Δ x := by
  induction h with
  | base hnb hty hc => exact .base hnb hty hc.forget
  | @pi o n A B d f x cs hty hent hin hev _ _ ihout =>
    exact .pi hty hent hin hev (fun p hp => ihout p hp)
  | ind hty hc hlen hreach hnamed _ => exact .ind hty hc.forget hlen hreach hnamed (fun _ h => nomatch h)

/-- **The transport, on the merged notion.**  The name moves along a
definitional equality of the subject, given the code the shape is
hereditarily typed at and that code's own naming.  The code knows the
type, so `appDF` applies, and the sub-shapes are typed at
the code's sub-codes, which name the sub-types.

One induction on `Named`, which is legal because the index is a variable:
the conclusion maps it to the constant `t'`, so `none` goes to `none` and
`some t` to `some t'`. -/
theorem TShape.Named.defeq_mem {Δ : List VExpr} (hΔ : ⊢ Δ) {o} {d x : TShape}
    (h : d.Named Δ x o) {T t' : VExpr} (hC : d.WF Δ T)
    (ht : ∀ t ∈ o, Δ ⊢ t ≡ t' : T) : d.Named Δ x (o.map fun _ => t') := by
  induction h generalizing T t' with
  | @base o d x hnb hty hc =>
    cases o with | none => exact .base hnb hty hc.forget | some t
    -- a code-shaped subject: its type is a sort, read off the code, and
    -- the equation is then an equation of types.  At every other head
    -- the clause does not mention the index.
    have hcode {k : Nat} {j : Univ} (hd : d = Shape.T (n := k) (.sort j)) :
        x.WF Δ t' := by
      subst hd
      have ⟨_, _, hT⟩ := WF.sort_iff.1 hC
      exact Shape.WF.conv hc (.step (hT.defeqDF (ht t rfl)).symm)
    refine .base hnb hty ?_
    cases hty <;> first | exact .bot_mem | exact hc | exact hcode rfl
  | @pi o n A B d f x cs hty hent hin hev hout ihin ihout =>
    cases o with | none => exact .pi hty hent hin hev hout | some t
    have hT := hC.2.2.2.2
    have hwf := (HasType.wf hty).2
    obtain ⟨_, hA⟩ := hwf.1
    obtain ⟨_, hB⟩ := hwf.2.1
    have htm (p) (hp : p ∈ cs) : Δ ⊢ p.1.tm : A := by
      cases hty with
      | bot =>
        obtain rfl : cs = [] := by
          simpa only [entries_bot, List.map_eq_nil_iff] using hent.symm
        cases hp
      | @lam _ _ _ _ _ _ _ _ _ _ _ _ hwl _ _ _ _ _ hA₀A =>
        have hmem : p.1 ∈ cs.map (·.1) := List.mem_map.2 ⟨p, hp, rfl⟩
        rw [← hent] at hmem
        simp only [entries, Shape.graph, List.mem_map] at hmem
        obtain ⟨e, he, hpe⟩ := hmem
        exact hpe ▸ hA₀A.defeqDF (hwl.2.2.1.1 e he).2.1
    refine .pi hty hent (fun p hp => hin p hp) hev (fun p hp => ?_)
    refine ihout p hp (.lookup hΔ hwf.2.2.2.1 hwf.2.2.2.1.canon hA hB (hev p hp)) ?_
    intro u hu
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hu
    subst hu
    exact .appDF (hT.defeqDF (ht t rfl)) (htm p hp)
  | @ind o n s ls as fc x qs hty hc hlen hreach hnamed hpn _ =>
    have hc' : x.WF Δ (o.map fun _ => t') := by
      cases o with
      | none => exact hc
      | some t => cases hty <;> first | exact .bot_mem | exact hc
    refine .ind hty hc' hlen hreach hnamed fun t₂ ht₂ => ?_
    cases o with
    | none => cases ht₂
    | some t =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ht₂
    subst ht₂
    refine (hpn t rfl).defeq hc.forget fun cn ls' ps d₀ t₀ T₀ c he hcs h1 hne => ?_
    obtain ⟨m, xs⟩ := x
    cases m with | zero => cases xs <;> cases he | succ m
    cases xs with
    | ctor cn₁ ls₁ ps₁ fl₁ fv₁ =>
      simp only [ctorHead, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨-, ls₂, as₂, h1', h2', h3', h4', h5'⟩ := TShape.HasType.ctor_named hΔ hty hC hcs h1 hne
      refine ⟨ls₂, as₂, h1', h2', h3', h4', ?_⟩
      rcases h5' with e | e
      · exact e ▸ ht t rfl
      · exact e.defeqDF (ht t rfl)
    | _ => cases he

/-- The transport at a name that is there. -/
theorem TShape.Named.defeq {Δ : List VExpr} (hΔ : ⊢ Δ) {T t t' : VExpr} {d x : TShape}
    (h : d.Named Δ x t) (hC : d.WF Δ T)
    (ht : Δ ⊢ t ≡ t' : T) : d.Named Δ x t' :=
  h.defeq_mem hΔ hC (by
    intro _ hu; simp only [Option.mem_def, Option.some.injEq] at hu; subst hu; exact ht)

/-- **The join of two compatible subjects at one type, at one level** —
`popl27`'s `WShape.HasType.join`.  The sort-typed shapes go to
`join_sort`, and `lam` appends graphs and concatenates generators. -/
theorem TShape.HasType.join_at {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {o} {y z : Shape n} {c : TShape}
    (hc : y.Compat Δ z) (hyD : c.Named Δ y.T o) (hzD : c.Named Δ z.T o) :
    (y.join z).T.HasType Δ c := by
  induction n generalizing o c with
  | zero =>
    have hy := hyD.hasType; have hz := hzD.hasType
    cases y with | bot => exact hz | sort r => cases z <;> exact hy
  | succ n ih
  have hy := hyD.hasType; have hz := hzD.hasType
  cases y with
  | bot => exact hz
  | sort => cases z <;> first | exact hy | exact absurd hc (fun x => x)
  | forallE A B d f =>
    cases hy with | forallE hd hf hw
    exact join_sort hΔ rfl (.forallE hd hf hw) hz hc
  | lam A₀ g =>
    cases z with | bot => exact hy | lam A₀' g' => ?_ | _ => cases hc
    cases hy with | @lam _ n₀ n' _ _ f A B d g₀ hd hfo hwg hwPi hwg₀ hg hg₀ev hg₀ty hdom
    cases hz with | @lam _ n₀' _ _ _ _ _ _ _ g₀' _ _ hwg' _ hwg₀' hg' hg₀ev' hg₀ty' hdom'
    refine .lam hd hfo (hwg.join hΔ hc hwg') hwPi (join_gen_wf hwg₀ hwg₀') ?_ ?_ ?_ hdom
    · exact join_gen_cover hΔ hwg₀ hwg₀' hg fun e he => (hg' e he).retype hc.1.symm
    · exact join_gen_code hΔ hwg₀ hwg₀' hg₀ev hg₀ev'
    exact join_gen_ty hΔ hg₀ty hg₀ty'
  | ind =>
    cases z with | ind => ?_ | _ => exact hy
    cases hy with | ind hw hr hfc =>
    exact join_sort hΔ rfl (.ind hw hr hfc) hz hc
  | ctor =>
    cases z with | bot => exact hy | ctor => ?_ | _ => cases hc
    cases hy with | ctor hw hwi hfc hcs hn hpl hr =>
    exact .ctor (hw.join hΔ hc (TShape.HasType.wf hz).1) hwi hfc hcs hn hpl hr
  | quot => exact hy
  | qmk =>
    cases z with | bot => exact hy | qmk => ?_ | _ => cases hc
    cases hy with | qmk hw hwi hr =>
    exact .qmk (hw.join hΔ hc (TShape.HasType.wf hz).1) hwi hr

/-- The same at the total level: lift both subjects to the common level
and join there. -/
theorem TShape.HasType.join {Δ : List VExpr} (hΔ : ⊢ Δ) {y z c : TShape}
    {o} (hc : y.Compat Δ z) (hy : c.Named Δ y o) (hz : c.Named Δ z o) :
    (y.join z).HasType Δ c := by
  refine .join_at hΔ ?_ (hy.lift_subject hΔ (Nat.le_max_left ..))
    (hz.lift_subject hΔ (Nat.le_max_right ..))
  exact (Compat.def (Nat.le_max_left ..) (Nat.le_max_right ..)).1 hc

theorem List.getElem?_zipWith_eq_some' {α β γ : Type _} {f : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β} {i : Nat} {c : γ}, (List.zipWith f l₁ l₂)[i]? = some c →
      ∃ a b, l₁[i]? = some a ∧ l₂[i]? = some b ∧ c = f a b
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: _, b :: _, 0, _, h => ⟨a, b, rfl, rfl, (Option.some.inj h).symm⟩
  | _ :: l₁, _ :: l₂, i+1, _, h => getElem?_zipWith_eq_some' (l₁ := l₁) (l₂ := l₂) (i := i) h

theorem List.getElem?_set_zero_succ {α : Type _} {l : List α} {x : α} {j : Nat} :
    (l.set 0 x)[j+1]? = l[j+1]? := by
  cases l <;> rfl

theorem List.getElem?_set_zero_zero {α : Type _} {l : List α} {x q : α}
    (h : (l.set 0 x)[0]? = some q) : q = x ∧ l ≠ [] := by
  cases l with
  | nil => cases h
  | cons => exact ⟨(Option.some.inj h).symm, List.cons_ne_nil _ _⟩

theorem TShape.forall₂_take_join {Δ : List VExpr} (hΔ : ⊢ Δ) {n} :
    ∀ {fv₁ fv₂ : List (Shape n)}, List.Forall₂ (Shape.Compat Δ) fv₁ fv₂ →
      (∀ x ∈ fv₁, x.WF Δ) → (∀ x ∈ fv₂, x.WF Δ) → ∀ i,
      List.Forall₂ (TShape.LE Δ) ((fv₁.map (·.T)).take i)
          (((List.zipWith Shape.join fv₁ fv₂).map (·.T)).take i) ∧
        List.Forall₂ (TShape.LE Δ) ((fv₂.map (·.T)).take i)
          (((List.zipWith Shape.join fv₁ fv₂).map (·.T)).take i)
  | _, _, .nil, _, _, i => by simp
  | _, _, .cons hab hrest, hw₁, hw₂, 0 => by simp
  | a :: _, b :: _, .cons hab hrest, hw₁, hw₂, i+1 => by
    have ⟨h₁, h₂⟩ := Shape.le_join hΔ (hw₁ a (.head _)) (hw₂ b (.head _)) hab
    have ⟨r₁, r₂⟩ := forall₂_take_join hΔ hrest (fun x hx => hw₁ x (.tail _ hx))
      (fun x hx => hw₂ x (.tail _ hx)) i
    exact ⟨.cons (TShape.LE.T.2 h₁) r₁, .cons (TShape.LE.T.2 h₂) r₂⟩

theorem forall₂_compat_refl {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {xs : List TShape}, (∀ x ∈ xs, x.WF Δ) → List.Forall₂ (TShape.Compat Δ) xs xs
  | [], _ => .nil
  | x :: _xs, h =>
    have hx := h x (.head _)
    .cons (.of_common_upper hΔ hx (.refl hx) (.refl hx))
      (forall₂_compat_refl hΔ fun y hy => h y (.tail _ hy))

theorem List.Forall₂.of_getElem? {α β : Type _} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {i : Nat} {a b}, l₁[i]? = some a →
      l₂[i]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons hab _, 0, _, _, h, h' => by
    cases Option.some.inj h; cases Option.some.inj h'; exact hab
  | _, _, .cons _ hr, _+1, _, _, h, h' => of_getElem? hr h h'

namespace TShape.Reach
variable {Δ : List VExpr} {dt : List VExpr → VExpr}

theorem join' {pre p ls vs r r'} (h₁ : Reach Δ dt pre p ls vs r) (h₂ : Reach Δ dt pre p ls vs r')
    (hne : ls ≠ []) (hc : r.Compat Δ r') : Reach Δ dt pre p ls vs (r.join r') := by
  match ls, vs, h₁, h₂ with
  | [], _, _, _ => exact absurd rfl hne
  | _ :: _, _ :: _, h₁, h₂ => exact .join h₁ h₂ hc
  | _ :: _, [], h₁, _ => cases h₁

/-- A chain along one constructor application's field labels moves to a label-equal one's. -/
theorem relabel_ctor (hΔ : ⊢ Δ) {cn ls ps fs cn' ls' ps' fs'}
    (hcl : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') {d t T c} (hc : CtorSpec cn d t T c)
    {i : Nat} (hi : i < fs.length) {p vs r}
    (h : Reach Δ (c.fieldTy ls ps) [] p (fs.take i) vs r) :
    Reach Δ (c.fieldTy ls' ps') [] p (fs'.take i) vs r := by
  have hlen : fs.length = fs'.length := by
    obtain ⟨rfl, -, d', t', T', c', hc', -, -, -, -, -, hf, hf', -⟩ := hcl
    omega
  refine h.relabel hΔ (by simp; omega) (fun j hj => ?_) (fun j l l' hl hl' => ?_)
  · have hj' : j ≤ i := by simp at hj; omega
    simp only [List.nil_append, List.take_take, Nat.min_eq_left hj']
    obtain ⟨x, hx⟩ : ∃ x, fs[j]? = some x := ⟨fs[j], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨x', hx'⟩ : ∃ x, fs'[j]? = some x := ⟨fs'[j], List.getElem?_eq_getElem (by omega)⟩
    by_cases hji : j = i
    · subst hji
      exact (hcl.field hΔ hc hx hx').1
    · exact (hcl.field hΔ hc hx hx').1
  · rw [List.getElem?_take] at hl hl'
    have hji : j < i := by
      by_cases hji : j < i
      · exact hji
      · rw [ite_eq_right hji] at hl; cases hl
    rw [ite_eq_left hji] at hl hl'
    simp only [List.nil_append, List.take_take, Nat.min_eq_left (Nat.le_of_lt hji)]
    exact (hcl.field hΔ hc hl hl').2

end TShape.Reach

/-- A Π-code's domain, read with its label. -/
theorem TShape.dom_wf {Δ : List VExpr} {q : TShape} {T : VExpr} (hw : q.WF Δ)
    (hD : q.DomAt Δ T) : q.dom.WF Δ T := by
  obtain ⟨n, s⟩ := q
  cases n with | zero => exact Shape.WF.bot_mem | succ n
  cases s with
  | forallE A B d g => exact Shape.WF.conv hw.2.2.1 hD.symm
  | _ => exact Shape.WF.bot_mem

/-- A code under which an informative shape is typed has an informative domain only if it is a
Π-code. -/
theorem TShape.isPi_of_named_dom {Δ : List VExpr} (hΔ : ⊢ Δ) {q y : TShape} (hy : y.2 ≠ .bot)
    (h : y.HasType Δ q.dom) : ∃ n A B d g, q = Shape.T (n := n+1) (.forallE A B d g) :=
  TShape.isPi_of_dom fun hq => hy (h.bot_r hΔ hq)

/-- **`Named` is closed under the join**, at one level: the joined graph's
entries are the two graphs' entries, so the generators concatenate.  This
is what lets a slot grow — `dir`'s upper bound dominates the join, and
`Interp` is downward closed, so the join is an approximant too. -/
theorem TShape.Named.join_at {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {o} {y z : Shape n} {d : TShape}
    (hc : y.Compat Δ z) (hy : d.Named Δ y.T o) (hz : d.Named Δ z.T o) :
    d.Named Δ (y.join z).T o := by
  induction n generalizing o d with
  | zero => cases y with | bot => exact hz | sort r => cases z <;> exact hy
  | succ n ih
  have hty : (y.join z).T.HasType Δ d := .join_at hΔ hc hy hz
  have hzw := hz.wf
  cases hy with
  | base hnb _ hcy => exact .base hnb hty (hcy.join_mem hΔ hc hz.wf)
  | @pi _ _ A B d₀ f _ csy htyy henty hiny hevy houty =>
    cases hz with
    | base hnb => cases hnb trivial
    | @pi _ _ _ _ _ _ _ csz htyz hentz hinz hevz houtz
    rcases entries_join (x := y) (y := z) with he | he | he
    · refine .pi (cs := csy ++ csz) hty (by rw [he, henty, hentz, List.map_append])
        (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) <;>
        rcases List.mem_append.1 hp with hp | hp
      all_goals first
        | exact hiny p hp | exact hinz p hp | exact hevy p hp
        | exact hevz p hp | exact houty p hp | exact houtz p hp
    · exact .pi (cs := csy) hty (by rw [he, henty]) hiny hevy houty
    · exact .pi (cs := csz) hty (by rw [he, hentz]) hinz hevz houtz
  | @ind _ _ s ls as fc _ qs₁ htyy hcy hleny hreachy hnamedy hpny =>
    cases y with
    | bot => exact hz
    | ctor cn ls₁ ps₁ fl₁ fv₁ => ?_
    | _ => cases htyy
    cases z with
    | bot => exact .ind htyy hcy hleny hreachy hnamedy hpny
    | ctor cn₂ ls₂ ps₂ fl₂ fv₂ => ?_
    | _ => cases hc
    cases hz with
    | base hnb => cases hnb trivial
    | @ind _ _ _ _ _ _ _ qs₂ htyz hczz hlenz hreachz hnamedz _ =>
    obtain ⟨hcl, hcf⟩ := hc
    obtain rfl : cn = cn₂ := hcl.1
    have hxw := (TShape.HasType.wf hty).1
    have hw₁ : ∀ x ∈ fv₁, x.WF Δ := (TShape.HasType.wf htyy).1.2.2.1
    have hw₂ : ∀ x ∈ fv₂, x.WF Δ := (TShape.HasType.wf htyz).1.2.2.1
    obtain ⟨-, -, hfcT⟩ := htyy.isType.ind_inv rfl
    have hfcW : fc.T.WF Δ := hfcT.wf.1
    have hlf₁ : fl₁.length = fv₁.length := (TShape.HasType.wf htyy).1.2.1.symm
    have hlf₂ : fl₂.length = fv₂.length := (TShape.HasType.wf htyz).1.2.1.symm
    have hlfv : fv₁.length = fv₂.length := Lean4Lean.List.Forall₂.length_eq hcf
    -- per field: the two sides' data, and a code above both reached along the join's fields
    have key : ∀ d' t T c, CtorSpec cn d' t T c → T.ctors = [c] →
        ∀ (i : Nat) (a b : Shape n) (l : VExpr) (q : TShape), fv₁[i]? = some a →
        fv₂[i]? = some b → fl₁[i]? = some l →
        ((List.zipWith TShape.join qs₁ qs₂).set 0 fc.T)[i]? = some q →
        Reach Δ (c.fieldTy ls₁ ps₁) [] fc.T (fl₁.take i)
          (((List.zipWith Shape.join fv₁ fv₂).map (·.T)).take i) q ∧
        q.WF Δ ∧ Named Δ q.dom a.T l ∧
        (∃ l₂ : VExpr, Named Δ q.dom b.T l₂ ∧ Δ ⊢ l₂ ≡ l : c.fieldTy ls₁ ps₁ (fl₁.take i)) ∧
        ((a.join b).T.2 ≠ .bot → q.DomAt Δ (c.fieldTy ls₁ ps₁ (fl₁.take i))) := by
      intro d' t T c hcs h1 i a b l q ha hb hl hq
      have hi : i < fv₁.length := (List.getElem?_eq_some_iff.1 ha).1
      obtain ⟨q₁, hq₁⟩ : ∃ q₁, qs₁[i]? = some q₁ :=
        ⟨_, List.getElem?_eq_getElem (by rw [hleny]; simpa [TShape.fields] using hi)⟩
      obtain ⟨q₂, hq₂⟩ : ∃ q₂, qs₂[i]? = some q₂ :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlenz]; simpa [TShape.fields, ← hlfv] using hi)⟩
      obtain ⟨l₂, hl₂⟩ : ∃ l₂, fl₂[i]? = some l₂ :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hy₁ : ((fv₁.map (·.T)))[i]? = some a.T := by rw [List.getElem?_map, ha]; rfl
      have hy₂ : ((fv₂.map (·.T)))[i]? = some b.T := by rw [List.getElem?_map, hb]; rfl
      obtain ⟨hRy, hDy⟩ := hreachy cn ls₁ ps₁ d' t T c rfl hcs h1 i a.T q₁ l hy₁ hq₁ hl
      obtain ⟨hRz, hDz⟩ := hreachz cn ls₂ ps₂ d' t T c rfl hcs h1 i b.T q₂ l₂ hy₂ hq₂ hl₂
      have hNy := hnamedy cn ls₁ ps₁ d' t T c rfl hcs h1 i a.T q₁ l hy₁ hq₁ hl
      have hNz := hnamedz cn ls₂ ps₂ d' t T c rfl hcs h1 i b.T q₂ l₂ hy₂ hq₂ hl₂
      have hfield := hcl.field hΔ hcs hl hl₂
      have hRz' := hRz.relabel_ctor hΔ (hcl.symm hΔ) hcs (by omega)
      obtain ⟨hm₁, hm₂⟩ := TShape.forall₂_take_join hΔ hcf hw₁ hw₂ i
      have hRy'' := hRy.mono_inp hΔ hm₁
      have hRz'' := hRz'.mono_inp hΔ hm₂
      have hJw : ∀ x ∈ ((List.zipWith Shape.join fv₁ fv₂).map (·.T)).take i, x.WF Δ :=
        fun x hx => (fields_wf hxw x (List.mem_of_mem_take hx)).1
      have hq₁w := hRy''.wf hΔ hfcW
      have hq₂w := hRz''.wf hΔ hfcW
      obtain ⟨hR, hle₁, hle₂⟩ : Reach Δ (c.fieldTy ls₁ ps₁) [] fc.T (fl₁.take i)
          (((List.zipWith Shape.join fv₁ fv₂).map (·.T)).take i) q ∧ q₁.LE Δ q ∧ q₂.LE Δ q := by
        cases i with
        | zero =>
          obtain ⟨rfl, -⟩ := List.getElem?_set_zero_zero hq
          rw [List.take_zero] at hRy hRz' ⊢
          cases hRy.nil_eq; cases hRz'.nil_eq
          exact ⟨.nil, .refl hfcW, .refl hfcW⟩
        | succ j =>
          rw [List.getElem?_set_zero_succ] at hq
          obtain ⟨q₁', q₂', h1', h2', rfl⟩ := List.getElem?_zipWith_eq_some' hq
          cases hq₁.symm.trans h1'; cases hq₂.symm.trans h2'
          have hcq := hRy''.compat hΔ hRz''
            (.of_common_upper hΔ hfcW (.refl hfcW) (.refl hfcW)) hfcW hfcW
            (forall₂_compat_refl hΔ hJw) hJw hJw
          refine ⟨hRy''.join' hRz'' ?_ hcq, TShape.le_join hΔ hq₁w hq₂w hcq⟩
          intro h0; rw [List.take_eq_nil_iff] at h0
          rcases h0 with h0 | h0
          · cases h0
          · subst h0; cases hl
      have hqT := hR.code hΔ hfcT
      have hqw := hR.wf hΔ hfcW
      have hd₁ := TShape.dom_mono hΔ hle₁ hqT
      have hd₂ := TShape.dom_mono hΔ hle₂ hqT
      refine ⟨hR, hqw, hNy.mono_r hΔ hd₁.1 hd₁.2, ⟨l₂, hNz.mono_r hΔ hd₂.1 hd₂.2,
        (hfield.2).symm⟩, fun hne => ?_⟩
      by_cases hab : a.IsBot
      · have ha0 := Shape.WF.eq_bot_of_isBot (hw₁ a (List.mem_of_getElem? ha)) hab
        have hbnb : b.T.2 ≠ .bot := by
          intro hb0; apply hne
          show Shape.join a b = .bot
          rw [ha0]; cases n <;> exact hb0
        obtain ⟨_, A, B, d₀, g₀, rfl⟩ := TShape.isPi_of_named_dom hΔ hbnb hNz.hasType
        exact TShape.DomAt.of_le hle₂ ((hDz hbnb).trans hfield.1.symm)
      · have hanb : a.T.2 ≠ .bot := fun h => hab (by
          show a.IsBot; rw [show a = .bot from h]; cases n <;> trivial)
        obtain ⟨_, A, B, d₀, g₀, rfl⟩ := TShape.isPi_of_named_dom hΔ hanb hNy.hasType
        exact TShape.DomAt.of_le hle₁ (hDy hanb)
    refine .ind (qs := (List.zipWith TShape.join qs₁ qs₂).set 0 fc.T) hty
      (hcy.join_mem hΔ ⟨hcl, hcf⟩ hzw) ?_ ?_ ?_ (fun t ht => (hpny t ht).congr rfl rfl)
    · simp only [List.length_set, List.length_zipWith, hleny, hlenz]
      show _ = ((List.zipWith Shape.join fv₁ fv₂).map _).length
      simp only [List.length_map, List.length_zipWith]
      change min (fv₁.map (·.T)).length (fv₂.map (·.T)).length = _
      simp only [List.length_map]
    · intro cn' ls' ps' d' t T c he hcs h1 i y q l hy hq hl
      cases he
      change ((List.zipWith Shape.join fv₁ fv₂).map (·.T))[i]? = some y at hy
      rw [List.getElem?_map] at hy
      obtain ⟨ab, hab, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨a, b, ha, hb, rfl⟩ := List.getElem?_zipWith_eq_some' hab
      have k := key d' t T c hcs h1 i a b l q ha hb hl hq
      exact ⟨k.1, k.2.2.2.2⟩
    · intro cn' ls' ps' d' t T c he hcs h1 i y q l hy hq hl
      cases he
      change ((List.zipWith Shape.join fv₁ fv₂).map (·.T))[i]? = some y at hy
      rw [List.getElem?_map] at hy
      obtain ⟨ab, hab, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨a, b, ha, hb, rfl⟩ := List.getElem?_zipWith_eq_some' hab
      obtain ⟨-, hqw, Ny, ⟨l₂, Nz, hl₂⟩, hD⟩ := key d' t T c hcs h1 i a b l q ha hb hl hq
      have hcab : a.Compat Δ b := List.Forall₂.of_getElem? hcf ha hb
      by_cases hj : (a.join b).IsBot
      · have hjw : (a.join b).WF Δ := by
          have := fields_wf hxw (a.join b).T (by
            show _ ∈ (List.zipWith Shape.join fv₁ fv₂).map (·.T)
            exact List.mem_map_of_mem (List.mem_of_getElem? hab))
          exact this.1
        exact .bot_subject (Shape.WF.eq_bot_of_isBot hjw hj)
          (TShape.HasType.join_at hΔ hcab Ny.forget Nz.forget)
      · have hne : (a.join b).T.2 ≠ .bot := fun h => hj (by
          show (a.join b).IsBot; rw [show a.join b = .bot from h]; cases n <;> trivial)
        have Nz' : Named Δ q.dom b.T (some l) :=
          Nz.defeq_mem hΔ (TShape.dom_wf hqw (hD hne)) fun t ht => by cases ht; exact hl₂
        exact ih hcab Ny Nz'

/-- The join, with the two sides at their own levels. -/
theorem TShape.Named.join {Δ : List VExpr} (hΔ : ⊢ Δ) {o} {y z d : TShape}
    (hc : y.Compat Δ z) (hy : d.Named Δ y o) (hz : d.Named Δ z o) :
    d.Named Δ (y.join z) o := by
  refine join_at hΔ ?_ (hy.lift_subject hΔ (Nat.le_max_left ..))
    (hz.lift_subject hΔ (Nat.le_max_right ..))
  exact (Compat.def (Nat.le_max_left ..) (Nat.le_max_right ..)).1 hc

/-- Nothing below a non-binder code binds: the order pins the head. -/
theorem TShape.not_binder_of_le {Δ : List VExpr} {a c : TShape} (h : a.LE Δ c)
    (hc : ¬ c.IsBinder) : ¬ a.IsBinder := by
  intro hb
  obtain ⟨n, s⟩ := a
  obtain ⟨k, s'⟩ := c
  cases n with | zero => cases s <;> exact hb | succ n
  obtain ⟨M, hkM, hnM, h2⟩ := h.src_succ
  cases k with
  | zero =>
    match s, s' with
    | .forallE .., .bot | .forallE .., .sort _ => cases h2
    | .ind .., .bot | .ind .., .sort _ => cases h2
    | .bot, _ | .sort _, _ | .lam .., _ | .ctor .., _ => exact hb
  | succ k
  match s, s' with
  | .forallE .., .forallE .. => exact hc trivial
  | .ind .., .ind .. => exact hc trivial
  | .forallE .., .bot | .forallE .., .sort _ | .forallE .., .lam .. | .forallE .., .ind ..
  | .forallE .., .ctor .. => cases h2
  | .ind .., .bot | .ind .., .sort _ | .ind .., .lam .. | .ind .., .forallE ..
  | .ind .., .ctor .. => cases h2
  | .bot, _ | .sort _, _ | .lam .., _ | .ctor .., _ => exact hb

/-- **A constructor shape's name moves to any other that its projections name**: no other part of
a clause reads it. -/
theorem TShape.Named.rename {Δ : List VExpr} {d x : TShape} {t t' : VExpr}
    (h : d.Named Δ x t)
    (hx : x.2 = .bot ∨ ∃ k cn ls ps fl fv, x = Shape.T (n := k+1) (.ctor cn ls ps fl fv))
    (hp : x.ProjNamed Δ t') : d.Named Δ x t' := by
  have hwx : x.WF Δ (some t) → x.WF Δ (some t') := by
    rcases hx with hb | ⟨k, cn, ls, ps, fl, fv, rfl⟩
    · obtain ⟨n, s⟩ := x
      change s = Shape.bot at hb
      subst hb; intro; exact Shape.WF.bot_mem
    · exact id
  cases h with
  | base hnb hty hc => exact .base hnb hty (hwx hc)
  | pi hty hent hin hev hout =>
    rcases hx with hb | ⟨k, cn, ls, ps, fl, fv, rfl⟩
    · exact .bot_subject hb hty
    · cases hty
  | ind hty hc₀ hlen hreach hnamed =>
    exact .ind hty (hwx hc₀) hlen hreach hnamed fun _ h => by cases h; exact hp

/-- A Π-shape. -/
def TShape.IsPi : TShape → Prop
  | ⟨0, _⟩ => False
  | ⟨_+1, .forallE ..⟩ => True
  | ⟨_+1, _⟩ => False

theorem TShape.IsPi.not_bot {p : TShape} (h : p.IsPi) : p.2 ≠ .bot := by
  obtain ⟨n, s⟩ := p
  cases n with | zero => cases h | succ n
  cases s <;> first | exact absurd h (fun x => x) | (intro h; cases h)

theorem TShape.IsPi.isBinder {p : TShape} (h : p.IsPi) : p.IsBinder := by
  obtain ⟨n, s⟩ := p
  cases n <;> cases s <;> first | exact h | exact trivial

/-- Below a Π-shape there are only `⊥` and Π-shapes: the order pins the
head, which is what lets an approximant of a Π type be analysed. -/
theorem TShape.isPi_or_bot_of_le {Δ : List VExpr} {p q : TShape} (h : p.LE Δ q)
    (hq : q.IsPi) : p.2 = .bot ∨ p.IsPi := by
  obtain ⟨n, s⟩ := p
  obtain ⟨k, s'⟩ := q
  cases k with | zero => cases hq | succ k
  cases s' with | forallE => ?_ | _ => cases hq
  obtain ⟨M, hkM, hnM, h2⟩ := h.at_succ
  cases n with
  | zero => cases s with | bot => exact .inl rfl | sort => cases h2
  | succ n
  cases s with | bot => exact .inl rfl | forallE => exact .inr trivial | _ => cases h2

/-- **The level-free lookup, read back at the graph's own level**:
`ShapeFun.Eval.toT`'s converse, up to the order.  A `TEvaluates` value is
below one the level-indexed lookup reaches, which is all an order
comparison between λ-shapes needs, since `Eval` is closed under `lower`.
The `join` case is where the graph's coherence comes in
(`ShapeFun.Eval.compat`). -/
theorem TEvaluates.toEval {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n} {A a : VExpr}
    {x : Shape n} (hwf : f.WF Δ A oB (@Shape.WF _ Δ _)) (hx : x.WF Δ)
    {c : TShape} (h : TEvaluates Δ f A a x.T c) :
    ∃ c' : Shape n, c.LE Δ c'.T ∧ f.Eval Δ (Shape.LE Δ) A a x c' := by
  induction h with
  | bot => exact ⟨.bot, TShape.bot_le' rfl, .bot⟩
  | entry e he hlab hin =>
    refine ⟨e.out, .refl (TShape.WF.T.2 (hwf.1 e he).2.2.2.forget), ?_⟩
    exact .entry e he hlab (TShape.LE.T.1 hin)
  | lower hle _ ih =>
    obtain ⟨c', hc', hev⟩ := ih
    exact ⟨c', hle.trans hΔ hc', hev⟩
  | join hc _ _ ih₁ ih₂
  obtain ⟨c₁, hc₁, hev₁⟩ := ih₁
  obtain ⟨c₂, hc₂, hev₂⟩ := ih₂
  have hw₁ := hev₁.wf hΔ (fun e he => (hwf.1 e he).2.2.2.forget)
  have hw₂ := hev₂.wf hΔ (fun e he => (hwf.1 e he).2.2.2.forget)
  have hcc : c₁.Compat Δ c₂ := hev₁.compat hΔ hwf.2 hx.coherent hev₂
  obtain ⟨hj₁, hj₂⟩ := Shape.le_join hΔ hw₁ hw₂ hcc
  refine ⟨c₁.join c₂, ?_, .join hcc hev₁ hev₂⟩
  exact TShape.join_le hΔ (hc₁.trans hΔ (TShape.LE.T.2 hj₁)) (hc₂.trans hΔ (TShape.LE.T.2 hj₂))

/-- A shape that dominates a λ-shape is one: the order pins the head
upward too. -/
def TShape.IsLam : TShape → Prop
  | ⟨0, _⟩ => False
  | ⟨_+1, .lam ..⟩ => True
  | ⟨_+1, _⟩ => False

theorem TShape.isLam_of_le {Δ : List VExpr} {x y : TShape} (h : x.LE Δ y)
    (hx : x.IsLam) : y.IsLam := by
  obtain ⟨n, s⟩ := x
  obtain ⟨k, s'⟩ := y
  cases n with | zero => cases hx | succ n
  cases s with | lam => ?_ | _ => cases hx
  obtain ⟨M, hkM, hnM, h2⟩ := h.src_succ
  cases k with | zero => cases s' <;> cases h2 | succ k
  cases s' with | lam => exact trivial | _ => cases h2

/-! ## The slot condition

A slot is one notion applied twice.  `Named` says a shape is hereditarily
typed at a code and names a term; a *slot* is that for the value, together
with the same for its code -- read at a sort, where `Named` degenerates to
the code naming its type.  There is no third conjunct and no bundle: the
naming travels inside the hereditary typing, so moving a name along a
definitional equality of the subject takes nothing beyond what the slot
already holds. -/

/-- `x` is hereditarily typed at the code `d` and names the term `t`, and
`d` names the type `T`. -/
def TShape.Slot (Δ : List VExpr) (T : VExpr) (d : TShape) (t : VExpr) (x : TShape) : Prop :=
  Named Δ d x t ∧ WF Δ d T

/-- **The transport, with nothing to pass in.** -/
theorem TShape.Slot.defeq {Δ : List VExpr} (hΔ : ⊢ Δ) {T t t' : VExpr} {d x : TShape}
    (h : d.Slot Δ T t x) (ht : Δ ⊢ t ≡ t' : T) : d.Slot Δ T t' x :=
  ⟨h.1.defeq hΔ h.2 ht, h.2⟩

/-- **The stage moves both halves at once**, which is the point of
bundling them: a slot moves without naming its parts. -/
theorem TShape.Slot.subst {Δ Θ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ)
    (W : SubstEq Θ τ τ Δ) {T t : VExpr} {d x : TShape}
    (h : d.Slot Δ T t x) :
    (d.subst τ).Slot Θ (T.subst τ) (t.subst τ) (x.subst τ) :=
  ⟨h.1.subst hΘ W, h.2.subst hΘ W⟩

/-- Conversion in the type: the code's naming is the only field that sees it. -/
theorem TShape.Slot.conv {Δ : List VExpr} {T T' t : VExpr} {d x : TShape}
    (h : d.Slot Δ T t x) (hT : TyEq Δ T' T) : d.Slot Δ T' t x :=
  ⟨h.1, Shape.WF.conv h.2 hT⟩
