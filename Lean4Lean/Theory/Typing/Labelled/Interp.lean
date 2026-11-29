import Lean4Lean.Theory.Typing.Labelled.RecSpec
import Lean4Lean.Theory.Typing.Labelled.QuotCurried

/-! # The interpretation relation

`Interp Δ Γ t σ ρ m` says that the shape `m` is a lower bound on an
interpretation of the term `t` at the **stage** `(Δ, σ)`, under the
valuation `ρ`.  It is `popl27`'s `LE_Interp`, with two changes.

* It carries a stage.  `Γ` is the context the term lives in, `Δ` the
  context the shape's labels live in, and `σ` a substitution from `Γ` to
  `Δ`.  This is intgrah's presheaf structure, spelled out
  syntactically: the "presheaf over contexts" is the family of relations
  indexed by `(Δ, σ)`, and naturality is the substitution lemma.
* Every binder rule extends the stage with a **label term** as well as the
  valuation with a shape.  The label comes from the graph entry, which is
  exactly what the gluing gives us.

Reading `m` as a lower bound is what makes the relation monotone
(`Interp.mono`), as in `popl27`.  There is no `⊥`-escape anywhere else: the
`bot` constructor covers every term.

A constant is read through the unfolding table `LModel.δ` (`const`), or, if
the environment records it as an inductive type former, a constructor or a
recursor, or it is one of the quotient's constants, as a curried graph
(`indConst`, `ctorConst`, `recConst`, `quotConst`, `mkConst`, `liftConst`);
every other constant has only `⊥`.

After the relation's own theory comes what a *stage* has to satisfy for it
to be of use: admissibility `Adm`, the three valuation relations it is
bounded by, and the semantic side conditions that `Interp.to_substTerm`
needs and the subject's syntax does not supply (`IsTypeAt` and `PinApp`,
collected per former as `VExpr.Pinned`).  All of them are stated
without `SoundTy`, which is what keeps this file below soundness. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## Valuations -/

/-- A valuation assigns each de Bruijn index a `TShape`. -/
def Valuation := Nat → TShape

/-- The empty valuation: every index maps to `⊥`. -/
def Valuation.nil : Valuation := fun _ => TShape.bot

/-- Push a new value onto the front of a valuation (under-binder extension). -/
def Valuation.push (ρ : Valuation) (u : TShape) : Valuation
  | 0 => u
  | n+1 => ρ n

/-- Drop the head, for going under a binder in the context. -/
def Valuation.tail (ro : Valuation) : Valuation := fun i => ro (i+1)

/-- Reindex a valuation along a substitution of the stage: the action of
the presheaf on morphisms, which for us is `Shape.subst` slotwise. -/
def Valuation.subst (ro : Valuation) (tau : Subst) : Valuation := fun i => (ro i).subst tau

@[simp] theorem Valuation.subst_push {ro : Valuation} {tau u} :
    (ro.push u).subst tau = (ro.subst tau).push (u.subst tau) := by
  funext i; cases i <;> rfl

/-- Pointwise order on valuations, at a stage, **over `Γ`'s variables
only**.  A `Valuation` is a total function, so it has slots past the end
of the context it interprets, and those are junk: a substitution into `Γ`
has `.bvar i` at every slot past `Γ`, in range or not.  Saying nothing
about them is what lets the junk go unmentioned, and `Lookup` is how the
context says where its variables stop — chosen over `i < Γ.length`
because `Lookup.weak'` already transports it across a context lift, which
a bare bound would need a new lemma for at every index-moving step. -/
def Valuation.LE (Δ Γ : List VExpr) (ρ ρ' : Valuation) : Prop :=
  ∀ {{i A}}, Lookup Γ i A → TShape.LE Δ (ρ i) (ρ' i)

/-- Pointwise well-formedness, over `Γ`'s variables only. -/
def Valuation.WF (Δ Γ : List VExpr) (ρ : Valuation) : Prop :=
  ∀ {{i A}}, Lookup Γ i A → TShape.WF Δ (ρ i)

theorem Valuation.LE.refl {Δ Γ : List VExpr} {ρ : Valuation} (h : ρ.WF Δ Γ) :
    ρ.LE Δ Γ ρ := fun {_ _} hlk => .refl (h hlk)

theorem Valuation.LE.push {Δ Γ : List VExpr} {A : VExpr} {ρ ρ' : Valuation}
    {u u' : TShape} :
    (ρ.push u).LE Δ (A :: Γ) (ρ'.push u') ↔ ρ.LE Δ Γ ρ' ∧ u.LE Δ u' :=
  ⟨fun H => ⟨fun {_ _} hlk => H (.succ hlk), H .zero⟩,
    fun ⟨H1, H2⟩ => fun {_ _} => fun
      | .zero => H2
      | .succ hlk => H1 hlk⟩

theorem Valuation.WF.push {Δ Γ : List VExpr} {A : VExpr} {ρ : Valuation} {u : TShape}
    (h : ρ.WF Δ Γ) (hu : u.WF Δ) : (ρ.push u).WF Δ (A :: Γ)
  | _, _, .zero => hu
  | _, _, .succ hlk => h hlk

theorem Valuation.WF.subst {Δ Θ Γ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ)
    (W : SubstEq Θ τ τ Δ) {ρ : Valuation} (h : ρ.WF Δ Γ) :
    (ρ.subst τ).WF Θ Γ := fun {_ _} hlk => (h hlk).subst hΘ W

/-! ## Paths through a curried shape

A curried constant's shape is a tree of graphs. A path through it is a list of positions, one per
graph; `follow` reads off the entries met along it. The positions, rather than the entries, are
what a clause indexes its per-node witnesses by, since they survive substitution, lifting and the
append that joins two graphs. -/

/-- The entries met along a path of positions through a shape's graphs. -/
def TShape.follow : TShape → List Nat → Option (List (Entry TShape))
  | _, [] => some []
  | m, i :: is => match m.entries[i]? with
    | none => none
    | some e => (e.out.follow is).map (e :: ·)

/-- **A code's chains along a shape's paths**: along each path of `m` of length at most `n`, every
entry is hereditarily typed and named at the domain of a code reached from `a` along the entries
before it, whose domain label is the expected type there when the entry is informative. -/
def TShape.Chain (Δ : List VExpr) (dt : List VExpr → VExpr) (pre : List VExpr) (a m : TShape)
    (n : Nat) : Prop :=
  ∀ path es, m.follow path = some es → es.length ≤ n → ∀ i (h : i < es.length), ∃ q,
    Reach Δ dt pre a ((es.map (·.tm)).take i) ((es.map (·.inp)).take i) q ∧
    Named Δ q.dom es[i].inp es[i].tm ∧
    (es[i].inp.2 ≠ .bot → q.DomAt Δ (dt (pre ++ (es.map (·.tm)).take i)))

/-- A chain moves to a bigger code. -/
theorem TShape.Chain.mono {Δ : List VExpr} (hΔ : ⊢ Δ) {dt : List VExpr → VExpr} {pre} {a a' m : TShape}
    {n : Nat} (h : a.Chain Δ dt pre m n) (hle : a.LE Δ a') (ht : a'.HasType Δ .type) :
    a'.Chain Δ dt pre m n := by
  intro path es hf hl i hi
  obtain ⟨q, hR, hN, hD⟩ := h path es hf hl i hi
  cases i with
  | zero =>
    cases hR.nil_eq
    have hd := TShape.dom_mono hΔ hle ht
    refine ⟨a', .nil, hN.mono_r hΔ hd.1 hd.2, fun hb => ?_⟩
    obtain ⟨_, A, B, d₀, g₀, rfl⟩ := TShape.isPi_of_named_dom hΔ hb hN.hasType
    exact TShape.DomAt.of_le hle (hD hb)
  | succ j =>
    refine ⟨q, hR.mono_code hΔ ?_ hle (TShape.HasType.wf ht).1, hN, hD⟩
    intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · cases h0
    · simp only [List.map_eq_nil_iff] at h0; subst h0; cases hi

theorem TShape.Chain.shift {Δ : List VExpr} {dt : List VExpr → VExpr} {pre₀ pre : List VExpr}
    {a m : TShape} {n : Nat} (h : a.Chain Δ (fun x => dt (pre₀ ++ x)) pre m n) :
    a.Chain Δ dt (pre₀ ++ pre) m n := by
  intro path es hf hl i hi
  obtain ⟨q, hR, hN, hD⟩ := h path es hf hl i hi
  exact ⟨q, hR.shift, hN, by simpa using hD⟩

theorem TShape.follow_bot_eq {n} {path : List Nat} {es : List (Entry TShape)}
    (h : (Shape.T (n := n) .bot).follow path = some es) : es = [] := by
  cases path with
  | nil => cases h; rfl
  | cons j is => simp [TShape.follow, TShape.entries_bot] at h

theorem TShape.follow_cons_ne_nil {m : TShape} {i : Nat} {is : List Nat}
    {es : List (Entry TShape)} (h : m.follow (i :: is) = some es) : es ≠ [] := by
  unfold follow at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact List.cons_ne_nil _ _

/-- The valuation of a list of inputs, outermost first. -/
def Valuation.ofList (xs : List TShape) : Valuation := fun i => xs.reverse[i]?.getD TShape.bot

/-- The first `m` of a list of shapes, padded with `⊥`. -/
abbrev padSlots (m : Nat) (L : List TShape) : List TShape := (L ++ List.replicate m TShape.bot).take m

/-- The fields' inputs, read from `src` (`fieldSrc`): the major premise's first `m` fields, `⊥`
where it has none; or, by position, the inputs at the indices, `⊥` where there is none. -/
abbrev fieldVals (d : VInductDecl) (m : Nat) (src : Option (List (Option Nat)))
    (xs : List TShape) : List TShape :=
  match src with
  | none => padSlots m (fieldSlots (xs.getLast?.getD TShape.bot))
  | some ixs => ixs.map fun o => (o.map fun i => xs.getD (recNB d + i) TShape.bot).getD TShape.bot

/-- The inputs the iota rule's right side is read under: the binders', then the fields'. -/
abbrev iotaList (d : VInductDecl) (m : Nat) (src : Option (List (Option Nat)))
    (xs : List TShape) : List TShape :=
  xs.take (recNB d) ++ fieldVals d m src xs

/-- The valuation the iota rule's right side is read under. -/
abbrev iotaVal (d : VInductDecl) (m : Nat) (src : Option (List (Option Nat)))
    (xs : List TShape) : Valuation :=
  Valuation.ofList (iotaList d m src xs)

/-- The stage a path's arguments give the telescope's next entry. -/
abbrev pathStage (pre : List (Entry TShape)) : Subst := Subst.dflt.consList (pre.map (·.tm))

/-- The valuation a path's inputs give the telescope's next entry. -/
abbrev pathVal (pre : List (Entry TShape)) : Valuation := Valuation.ofList (pre.map (·.inp))

/-! ## The relation -/

/-- `m` approximates the interpretation of `t` at stage `(Δ, σ)` under `ρ`. -/
inductive Interp (Δ : List VExpr) : List VExpr → VExpr → Subst → Valuation → TShape → Prop where
  /-- `⊥` approximates everything. -/
  | bot {n} : Interp Δ Γ t σ ρ (Shape.T (n := n) .bot)
  | bvar : Lookup Γ i A → TShape.LE Δ m (ρ i) →
    Interp Δ Γ (.bvar i) σ ρ m
  | sort : TShape.LE Δ m (.sort (Univ.mk r)) → Interp Δ Γ (.sort r) σ ρ m
  /-- A constant in the unfolding table is read as its body at its levels, below an approximant
  of the body that is typed at an approximant of the constant's type and names the constant. The
  body is closed, so it is interpreted in the empty context, at a stage and valuation of its own:
  in the empty context every stage is equivalent to every other (`Interp.stage`). The typing is
  a premise, as the fixed point's is in `popl27`: a recursive body reads the constant itself, so
  its typing cannot come from the body's soundness. The table is not read at a type former,
  which has a clause of its own. -/
  | const {σ₀ ρ₀} {ci : VConstant} {m' a : TShape} : LModel.δ c = some b →
    LModel.env.inducts c = none → Interp Δ [] (b.instL ls) σ₀ ρ₀ m' →
    LModel.env.constants c = some ci → Interp Δ [] (ci.type.instL ls) σ₀ ρ₀ a →
    a.HasType Δ .type → a.Slot Δ (ci.type.instL ls) (.const c ls) m' → m.LE Δ m' →
    Interp Δ Γ (.const c ls) σ ρ m
  /-- A **type former** is read as a curried graph along its telescope of parameters and indices,
  whose inputs are typed as a constructor's are (`dom`). A full path ends below the inductive
  shape at its arguments whose field code is an approximant of the field telescope
  (`indFields`) at the path's arguments and inputs (`fcs`), and a type. -/
  | indConst {s d t T} {cs : TShape} {dom fcs : List Nat → TShape} : IndSpec s d t T →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    CurriedI (fun _ _ _ _ => True) Δ [] [] (indArgTys d T ls) cs → cs.WF Δ →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (indArgTys d T ls).length →
      Interp Δ (teleCtx (indArgTys d T ls) pre.length) (teleEntry (indArgTys d T ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path)) →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (indArgTys d T ls).length →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (indArgTys d T ls) pre.length).subst (pathStage pre))
        e.tm e.inp) →
    (∀ path es, cs.follow path = some es → es.length = (indArgTys d T ls).length →
      Interp Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage es) (pathVal es)
        (fcs path)) →
    (∀ path es, cs.follow path = some es → es.length = (indArgTys d T ls).length →
      (fcs path).HasType Δ .type ∧
      (cs.leafOf es).LE Δ (TShape.indAtomF s ls (es.map (·.tm)) (fcs path))) →
    TShape.LE Δ m cs → Interp Δ Γ (.const s ls) σ ρ m
  /-- A **constructor** is read as a curried graph along its parameters and fields, ending in a
  constructor shape at those arguments whose fields are below the field inputs. Each input is
  hereditarily typed at an approximant of its argument's type, read at the arguments and inputs
  before it (`dom`, by the input's position): that is what the constant's semantic typing is built
  from, as `lam`'s inputs are typed at its domain's approximant. -/
  | ctorConst {cn d t T c} {cs : TShape} {dom dcod : List Nat → TShape} :
    CtorSpec cn d t T c → LModel.δ cn = none → LModel.env.inducts cn = none →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs → cs.WF Δ →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path)) →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp) →
    (∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) (dcod path)) →
    (∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es)) →
    TShape.LE Δ m cs → Interp Δ Γ (.const cn ls) σ ρ m
  /-- A **recursor** that eliminates into every sort, of a block's own type or an auxiliary type
  (`RecSpecG`), is read as a curried graph along its
  arguments. A full path's leaf is below the iota rule's right side for the constructor the major
  premise is at the stage (`RecWitness`), read at the recursor's binders' labels and that
  constructor's field labels, under the binders' inputs and the major premise's constructor
  shape's fields. Each input, and each leaf, is hereditarily typed at an approximant of its type
  (`dom`, `dcod`), read at the arguments and inputs before it. The witnesses are indexed by the
  path's positions. -/
  | recConst {rn d j Tj} {cs : TShape} {dom dcod : List Nat → TShape} {wq : List Nat → Nat}
      {wc : List Nat → VConstructor} {wf : List Nat → List VExpr} :
    RecSpecG rn d j Tj → LModel.δ rn = none → LModel.env.inducts rn = none →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
    CurriedI (fun _ _ _ _ => True) Δ [] [] (recArgTys d j Tj ls) cs → cs.WF Δ →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (recArgTys d j Tj ls).length →
      Interp Δ (teleCtx (recArgTys d j Tj ls) pre.length)
        (teleEntry (recArgTys d j Tj ls) pre.length) (pathStage pre) (pathVal pre) (dom path)) →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (recArgTys d j Tj ls).length →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (recArgTys d j Tj ls) pre.length).subst (pathStage pre))
        e.tm e.inp) →
    (∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      RecWitness Δ d j Tj ls (es.map (·.tm)) (es.map (·.inp)) (wq path) (wc path) (wf path)) →
    (∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      Interp Δ ((iotaCtx d (wc path)).map (·.instL ls)).reverse
        ((iotaBody d (wq path) (wc path)).instL ls) (iotaStage d (es.map (·.tm)) (wf path))
        (iotaVal d (wc path).fields.length (fieldSrc d ls (wc path)) (es.map (·.inp)))
        (leafOut es)) →
    (∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      Interp Δ (recArgTys d j Tj ls).reverse (recCod d j Tj) (pathStage es) (pathVal es)
        (dcod path)) →
    (∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((recCod d j Tj).subst (pathStage es))
        (VExpr.appN (.const rn ls) (es.map (·.tm))) (leafOut es)) →
    TShape.LE Δ m cs → Interp Δ Γ (.const rn ls) σ ρ m
  /-- `Quot` is read as a curried graph along `α r`, ending in its label-only shape. -/
  | quotConst {u : VLevel} {c : TShape} : QuotSpec → ls = [u] → u.WF LModel.U →
    Curried (quotOut ls) Δ [] (quotArgTys ls) c → c.WF Δ → TShape.LE Δ m c →
    Interp Δ Γ (.const ``Quot ls) σ ρ m
  /-- `Quot.mk` is read as a constructor is: a curried graph along `α r a` whose inputs are
  typed at approximants of their types, ending in a `qmk` shape below `a`'s input. -/
  | mkConst {u : VLevel} {cs : TShape} {dom : List Nat → TShape} :
    QuotSpec → ls = [u] → u.WF LModel.U →
    CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) cs → cs.WF Δ →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path)) →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp) →
    TShape.LE Δ m cs → Interp Δ Γ (.const ``Quot.mk ls) σ ρ m
  /-- `Quot.lift` is read as a recursor is: a curried graph along its six arguments whose full
  paths' leaves are below `f a` (`LiftWitness`), read at the path's labels and `a`, under the
  path's inputs and the major premise's element. Each input and each leaf is hereditarily typed
  at an approximant of its type. -/
  | liftConst {u v : VLevel} {cs : TShape} {dom dcod : List Nat → TShape} {wa : List Nat → VExpr} :
    QuotSpec → ls = [u, v] → u.WF LModel.U → v.WF LModel.U →
    CurriedI (fun _ _ _ _ => True) Δ [] [] (liftArgTys ls) cs → cs.WF Δ →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (liftArgTys ls).length →
      Interp Δ (teleCtx (liftArgTys ls) pre.length) (teleEntry (liftArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path)) →
    (∀ path pre e, cs.follow path = some (pre ++ [e]) → pre.length < (liftArgTys ls).length →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (liftArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp) →
    (∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      LiftWitness Δ u (es.map (·.tm)) (es.map (·.inp)) (wa path)) →
    (∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      Interp Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
        (liftStage (es.map (·.tm)) (wa path)) (Valuation.ofList (liftList (es.map (·.inp))))
        (leafOut es)) →
    (∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      Interp Δ (liftArgTys ls).reverse (.bvar 3) (pathStage es) (pathVal es) (dcod path)) →
    (∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.bvar 3).subst (pathStage es))
        (VExpr.appN (.const ``Quot.lift ls) (es.map (·.tm))) (leafOut es)) →
    TShape.LE Δ m cs → Interp Δ Γ (.const ``Quot.lift ls) σ ρ m
  /-- Application is the **graph lookup at the syntactic label**. The argument's type is not
  recorded by `VExpr.app`; it is read off the function's λ-shape, whose domain label `A` (a term
  of `Δ`) every entry's type agrees with (`Shape.WF`). The label is `(A, a[σ])`. -/
  | app {n} {g : ShapeFun n} {x y : TShape} {A : VExpr} :
    Interp Δ Γ F σ ρ (Shape.T (n := n+1) (ShapeS.lam A g)) →
    Interp Δ Γ a σ ρ x →
    TEvaluates Δ g A (a.subst σ) x y →
    TShape.LE Δ m y →
    -- the label types the argument, *stably*: this is what makes the clause
    -- stage-invariant, and the only place the lookup's type is pinned
    Stable Δ Γ σ a A →
    Interp Δ Γ (.app F a) σ ρ m
  /-- The binder rule. The shape is labelled by the domain `A[σ]`, and each entry of the graph
  is a *probe*: a label term `e.tm` at a type definitionally equal to the domain, an input typed
  at the domain shape, and the body's interpretation at the stage extended by that term. -/
  | lam {n} {g : ShapeFun n} {d : TShape} {A b : VExpr} :
    Interp Δ Γ A σ ρ d →
    TShape.HasType Δ d TShape.type →
    Shape.WF Δ (Shape.lam (A.subst σ) g) →
    (∀ e ∈ g, TShape.Named Δ d e.inp.T e.tm) →
    (∀ e ∈ g, Interp Δ (A :: Γ) b (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) →
    TShape.LE Δ m (Shape.T (n := n+1) (ShapeS.lam (A.subst σ) g)) →
    (∃ u, Γ ⊢ A : .sort u) →
    Interp Δ Γ (.lam A b) σ ρ m
  /-- The Π-shape carries the syntactic pair `(A[σ], B[σ.lift])`. That label is the whole
  gluing trick: Π-injectivity falls out of soundness by projecting it. -/
  | forallE {n} {g : ShapeFun n} {d : Shape n} {A B : VExpr} :
    Interp Δ Γ A σ ρ (Shape.T d) →
    TShape.HasType Δ (Shape.T d) TShape.type →
    Shape.WF (n := n+1) Δ (.forallE (A.subst σ) (B.subst σ.lift) d g) →
    (∀ e ∈ g, TShape.Named Δ d.T e.inp.T e.tm) →
    (∀ e ∈ g, Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) →
    TShape.LE Δ m (Shape.T (n := n+1) (.forallE (A.subst σ) (B.subst σ.lift) d g)) →
    (∃ u, Γ ⊢ A : .sort u) → (∃ v, A :: Γ ⊢ B : .sort v) →
    Interp Δ Γ (.forallE A B) σ ρ m
  /-- A **projection** is read off its subject's constructor shape, of a one-constructor type
  outside `Prop`: below the field at its index. -/
  | proj {x y : TShape} :
    Interp Δ Γ e σ ρ x → x.fields[k]? = some y →
    (∀ cn ls ps d t T c, x.ctorHead = some (cn, ls, ps) → CtorSpec cn d t T c →
      ∀ j ≤ k, d.ProjAllowed c ls j) →
    TShape.LE Δ m y → Interp Δ Γ (.proj s k e) σ ρ m

/-- A constant's type is closed, so a stage leaves it alone. -/
theorem LModel.constType_subst {c : Name} {ci : VConstant} {ls : List VLevel}
    (hc : LModel.env.constants c = some ci) (σ : Subst) :
    (ci.type.instL ls).subst σ = ci.type.instL ls :=
  let ⟨_, h⟩ := henv.constWF hc
  (h.closedN henv trivial).instL.subst_eq Subst.Fixes.zero

theorem Interp.of_bot {Δ Γ σ ρ} {t : VExpr} {m : TShape} (h : m.2 = .bot) :
    Interp Δ Γ t σ ρ m := by
  have hm : m = Shape.T (n := m.1) m.2 := rfl
  rw [h] at hm
  exact hm ▸ .bot

/-! ## Monotonicity

Both directions `popl27` has: down in the shape, up in the valuation.
Neither touches the stage, so both are the same induction as there. -/

theorem Interp.wf {Δ Γ : List VExpr} {t : VExpr} {σ ρ m}
    (H : Interp Δ Γ t σ ρ m) : m.WF Δ := by
  induction H with
  | bot => exact .bot
  | bvar _ h | sort h
  | app _ _ _ h | lam _ _ _ _ _ h | forallE _ _ _ _ _ h | indConst _ _ _ _ _ _ _ _ _ h
  | ctorConst _ _ _ _ _ _ _ _ _ _ _ h | recConst _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact h.wf
  | quotConst _ _ _ _ _ h | mkConst _ _ _ _ _ _ _ h | liftConst _ _ _ _ _ _ _ _ _ _ _ _ h =>
    exact h.wf
  | const _ _ _ _ _ _ _ h | proj _ _ _ h => exact h.wf
  -- `const` reads `m` off its subderivation, so the bound is there

theorem Interp.mono (hΔ : ⊢ Δ) {Γ : List VExpr} {t : VExpr} {σ ρ} {m m' : TShape}
    (h : m.LE Δ m') (H : Interp Δ Γ t σ ρ m') :
    Interp Δ Γ t σ ρ m := by
  induction H generalizing m with
  | bot =>
    obtain ⟨k, s⟩ := m
    cases show s = .bot from TShape.le_bot hΔ rfl h
    exact .bot
  | bvar hlk h1 => exact .bvar hlk (h.trans hΔ h1)
  | sort h1 => exact .sort (h.trans hΔ h1)
  | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 (h.trans hΔ h8)
  | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 (h.trans hΔ h10)
  | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (h.trans hΔ h12)
  | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (h.trans hΔ h14)
  | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 (h.trans hΔ h6)
  | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 (h.trans hΔ h8)
  | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (h.trans hΔ h13)
  | app hF ha hev h1 hty => exact .app hF ha hev (h.trans hΔ h1) hty
  | lam hA hd hwf hNV hbody h1 hAt => exact .lam hA hd hwf hNV hbody (h.trans hΔ h1) hAt
  | forallE hA hd hwf hNV hbody h1 hAt hBt =>
    exact .forallE hA hd hwf hNV hbody (h.trans hΔ h1) hAt hBt
  | proj hx hy hc h1 => exact .proj hx hy hc (h.trans hΔ h1)

theorem Interp.mono_val {Γ : List VExpr} {t : VExpr} {σ} {ρ ρ' : Valuation} {m : TShape}
    (hΔ : ⊢ Δ) (hρ : ρ.LE Δ Γ ρ') (H : Interp Δ Γ t σ ρ m) : Interp Δ Γ t σ ρ' m := by
  induction H generalizing ρ' with
  | bot => exact .bot
  | bvar hlk h1 => exact .bvar hlk (h1.trans hΔ (hρ hlk))
  | sort h1 => exact .sort h1
  | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
  | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
  | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
  | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | app _ _ hev h1 hty ihF iha => exact .app (ihF hρ) (iha hρ) hev h1 hty
  | lam _ hd hwf hNV _ h1 hAt ihA ihbody =>
    refine .lam (ihA hρ) hd hwf hNV (fun e he => ?_) h1 hAt
    exact ihbody e he (Valuation.LE.push.2 ⟨hρ, .refl (hwf.2.2.1.1 e he).2.2.1⟩)
  | forallE _ hd hwf hNV _ h1 hAt hBt ihA ihbody =>
    refine .forallE (ihA hρ) hd hwf hNV (fun e he => ?_) h1 hAt hBt
    exact ihbody e he (Valuation.LE.push.2 ⟨hρ, .refl (hwf.2.2.2.1.1 e he).2.2.1⟩)
  | proj _ hy hc h1 ih => exact .proj (ih hρ) hy hc h1

/-! ### Changing the context

With the labels' typings in the clauses, an interpretation no longer
reads at *any* context: it reads at any context the typings survive in,
which is any context definitionally equal to this one.  That is all the
binder congruences need — they move a body from `A :: Γ` to `A' :: Γ`
after the domain has changed — and it is what the annotations' typings
buy. -/

theorem SubstEq.id_lift {Γ Γ' : List VExpr} {A : VExpr} {u : VLevel} (hΓ' : ⊢ Γ')
    (W : SubstEq Γ' .id .id Γ) (hA : Γ ⊢ A : .sort u) :
    SubstEq (A :: Γ') .id .id (A :: Γ) := by
  have h := W.lift hA
  simpa using h

/-- The context change the binder congruences need: the head has moved
along a definitional equality. -/
theorem SubstEq.defeqHead {Γ : List VExpr} {A A' : VExpr} {u : VLevel} (hΓ : ⊢ Γ)
    (hAA' : Γ ⊢ A ≡ A' : .sort u) : SubstEq (A' :: Γ) .id .id (A :: Γ) := by
  have := (SubstEq.id hΓ).lift_at hAA'.hasType.1 (by simpa using hAA')
  simpa using this

/-- The lookup transport `Interp.ctx` asks for when only the head of the
context changed, which is the only way its callers use it. -/
theorem Lookup.cons_head {Γ : List VExpr} {A A' : VExpr} :
    ∀ {{i B}}, Lookup (A :: Γ) i B → ∃ B', Lookup (A' :: Γ) i B'
  | _, _, .zero => ⟨_, .zero⟩
  | _, _, .succ h => ⟨_, .succ h⟩

/-- The lookup transport `Interp.ctx` asks for, extended by a binder. -/
theorem Lookup.cons_transport {Γ Γ' : List VExpr} {A : VExpr}
    (hL : ∀ {{i B}}, Lookup Γ i B → ∃ B', Lookup Γ' i B') :
    ∀ {{i B}}, Lookup (A :: Γ) i B → ∃ B', Lookup (A :: Γ') i B'
  | _, _, .zero => ⟨_, .zero⟩
  | _, _, .succ h => match hL h with | ⟨_, h'⟩ => ⟨_, .succ h'⟩

theorem Interp.ctx {Δ Γ : List VExpr} {t σ ρ m} (H : Interp Δ Γ t σ ρ m)
    {Γ' : List VExpr} (hΓ' : ⊢ Γ') (W : SubstEq Γ' .id .id Γ)
    (hL : ∀ {{i A}}, Lookup Γ i A → ∃ A', Lookup Γ' i A') : Interp Δ Γ' t σ ρ m := by
  induction H generalizing Γ' with
  | bot => exact .bot
  | bvar hlk h => obtain ⟨_, hlk'⟩ := hL hlk; exact .bvar hlk' h
  | sort h => exact .sort h
  | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
  | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
  | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
  | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | app _ _ hev h hty ihF iha => exact .app (ihF hΓ' W hL) (iha hΓ' W hL) hev h (hty.ctx W)
  | @lam _ _ _ _ _ _ _ A _ _ hd hwf hNV _ h hAt ihA ihbody =>
    obtain ⟨u, hA⟩ := hAt
    have hA' : Γ' ⊢ A ≡ A : .sort u := hA.ctx_id hΓ' W
    refine .lam (ihA hΓ' W hL) hd hwf hNV (fun e he => ?_) h ⟨u, hA'⟩
    exact ihbody e he ⟨hΓ', _, hA'⟩ (W.id_lift hΓ' hA) (Lookup.cons_transport hL)
  | @forallE _ _ _ _ _ _ _ A B _ hd hwf hNV _ h hAt hBt ihA ihbody =>
    obtain ⟨u, hA⟩ := hAt
    obtain ⟨v, hB⟩ := hBt
    have hA' : Γ' ⊢ A ≡ A : .sort u := hA.ctx_id hΓ' W
    have hΓ'A : ⊢ (A :: Γ') := ⟨hΓ', _, hA'⟩
    refine .forallE (ihA hΓ' W hL) hd hwf hNV (fun e he => ?_) h ⟨u, hA'⟩
      ⟨v, hB.ctx_id hΓ'A (W.id_lift hΓ' hA)⟩
    exact ihbody e he hΓ'A (W.id_lift hΓ' hA) (Lookup.cons_transport hL)
  | proj _ hy hc h ih => exact .proj (ih hΓ' W hL) hy hc h

/-! ## Constructors at the canonical shape

`popl27`'s primed forms.  Each takes the well-formedness that `LE` needs to
be reflexive, which `popl27` gets from its shapes being a `WF` subtype. -/

theorem Interp.sort' {Δ Γ σ ρ r} :
    Interp Δ Γ (.sort r) σ ρ (.sort (Univ.mk r)) :=
  .sort (TShape.LE.refl (a := .sort (Univ.mk r)) trivial)

theorem Interp.le_sort {Δ Γ σ ρ m r}
    (H : Interp Δ Γ (.sort r) σ ρ m) : m.LE Δ (.sort (Univ.mk r)) := by
  cases H with
  | bot => exact TShape.bot_le' rfl
  | sort h => exact h

/-- A variable's approximant is below its slot.  One-directional: the
converse would have to produce the clause's `Lookup`, and a shape sitting
below a slot says nothing about the context. -/
theorem Interp.bvar_le {Δ Γ σ ρ m i} (H : Interp Δ Γ (.bvar i) σ ρ m) :
    m.LE Δ (ρ i) := by
  cases H with
  | bot => exact TShape.bot_le' rfl
  | bvar _ h => exact h

theorem Interp.le_forallE {Δ Γ σ ρ m A B}
    (H : Interp Δ Γ (.forallE A B) σ ρ m) :
    m.2 = .bot ∨
    ∃ n, ∃ d : Shape n, ∃ g : ShapeFun n,
      m.LE Δ (Shape.T (n := n+1) (.forallE (A.subst σ) (B.subst σ.lift) d g)) := by
  cases H with
  | bot => exact .inl rfl
  | forallE _ _ _ _ _ h => exact .inr ⟨_, _, _, h⟩

/-! ## The Π label, in and out

This is intgrah's `mem_piAtom_pi_iff`, and the point of the whole
labelling.  He proves that the label-only Π atom is a member of a Π value
**iff** its label is the reindexed label; equality of labels there is
equality in his quotient, which is definitional equality, which is our
`PiLabelEq`.

`popl27` has nothing like this.  In its place `popl27` carries a second
inductive with one constructor per term former running in lockstep with
the semantics, so that the logical relation can read the head former back
out — and then needs `LogRel.lean` plus
`Adequacy.lean` to connect it to reduction.  Here the head former is
*inside the shape*, so reading it back is a projection out of the order.

Both directions hold, and neither needs soundness: `piAtom` builds the
probe, `le_piAtom` reads the label off it.  Soundness is what lets the two
be composed across a definitional equality, which is how `forallE_inv`
will go. -/

/-- The probe exists: a well-typed Π has its own label-only atom among its
approximants. -/
theorem Interp.piAtom (hA : Δ ⊢ A.subst σ : .sort u)
    (hB : A.subst σ :: Δ ⊢ B.subst σ.lift : .sort v)
    (hAΓ : Γ ⊢ A : .sort u) (hBΓ : A :: Γ ⊢ B : .sort v) :
    Interp Δ Γ (.forallE A B) σ ρ (Shape.T (n := 1) (.piAtom (A.subst σ) (B.subst σ.lift))) :=
  .forallE (d := (.bot : Shape 0)) .bot (.bot (.sort rfl)) (.piAtom hA hB) nofun nofun
    (TShape.LE.T.2 (.refl (.piAtom hA hB))) ⟨u, hAΓ⟩ ⟨v, hBΓ⟩

/-- And the probe reports: if the atom approximates `⟦forallE A B⟧`, its
label is definitionally the Π's own label.  Π-injectivity is this plus
soundness, with no adequacy in between. -/
theorem Interp.le_piAtom (H : Interp Δ Γ (.forallE A B) σ ρ (Shape.T (n := 1) (.piAtom A' B'))) :
    PiLabelEq Δ A' B' (A.subst σ) (B.subst σ.lift) := by
  cases H with | forallE _ _ _ _ _ h
  have h' := (TShape.LE.def_mp (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _)) h
  rw [Shape.lift_piAtom, Shape.lift_self] at h'
  exact Shape.piAtom_le_forallE h'

/-! ## Naturality in the stage

The presheaf property, and the reason every shape-level notion had to be
shown stable under `Shape.subst` first.  For intgrah this is
functoriality of `ΩLower` and costs nothing; here the stage is raw syntax,
so it is an induction, and each case is the corresponding `subst` lemma
one level down.

Note the term's own context `Γ` does not move: only the stage does.  That
is what makes this independent of the substitution lemma for terms, which
moves `Γ` and leaves the stage's shape alone. -/

/-- An entry, read at a later stage. -/
def Entry.substT (τ : Subst) (e : Entry TShape) : Entry TShape :=
  ⟨e.tm.subst τ, e.inp.subst τ, e.out.subst τ⟩

theorem TShape.leafOf_subst {τ : Subst} (m : TShape) (es : List (Entry TShape)) :
    (m.subst τ).leafOf (es.map (Entry.substT τ)) = (m.leafOf es).subst τ := by
  unfold leafOf; rw [List.getLast?_map]; cases es.getLast? <;> rfl

theorem TShape.follow_subst {τ : Subst} : ∀ {m : TShape} {path : List Nat},
    (m.subst τ).follow path = (m.follow path).map (·.map (Entry.substT τ))
  | _, [] => rfl
  | m, i :: is => by
    have he : (m.subst τ).entries[i]? = (m.entries[i]?).map (Entry.substT τ) := by
      rw [entries_subst, List.getElem?_map]; rfl
    unfold follow
    rw [he]
    cases m.entries[i]? with
    | none => rfl
    | some e =>
      show ((e.out.subst τ).follow is).map _ = ((e.out.follow is).map _).map _
      rw [follow_subst]; cases e.out.follow is <;> rfl

theorem TShape.follow_subst_inv {m : TShape} {τ : Subst} {path : List Nat}
    {pre : List (Entry TShape)} {e : Entry TShape}
    (h : (m.subst τ).follow path = some (pre ++ [e])) :
    ∃ pre₀ e₀, m.follow path = some (pre₀ ++ [e₀]) ∧ pre = pre₀.map (Entry.substT τ) ∧
      e = Entry.substT τ e₀ := by
  rw [follow_subst] at h
  obtain ⟨L, hL, he⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨L₁, L₂, rfl, h1, h2⟩ := List.map_eq_append_iff.1 he
  obtain ⟨e₀, rfl, rfl⟩ := List.map_eq_singleton_iff.1 h2
  exact ⟨L₁, e₀, hL, h1.symm, rfl⟩

theorem Valuation.ofList_map {τ : Subst} (xs : List TShape) :
    Valuation.ofList (xs.map (·.subst τ)) = (Valuation.ofList xs).subst τ := by
  funext i
  simp only [Valuation.ofList, Valuation.subst, ← List.map_reverse, List.getElem?_map]
  cases xs.reverse[i]? <;> rfl

theorem pathStage_map {τ : Subst} (pre : List (Entry TShape)) :
    pathStage (pre.map (Entry.substT τ)) = (pathStage pre).comp τ := by
  simp [pathStage, VExpr.Subst.consList_comp, List.map_map, Function.comp_def, Entry.substT]

theorem pathVal_map {τ : Subst} (pre : List (Entry TShape)) :
    pathVal (pre.map (Entry.substT τ)) = (pathVal pre).subst τ := by
  rw [pathVal, pathVal, ← Valuation.ofList_map]
  simp [List.map_map, Function.comp_def, Entry.substT]

/-- The entries of a well-formed shape are well formed. -/
theorem TShape.entries_wf {Δ : List VExpr} {m : TShape} (hw : m.WF Δ) {e : Entry TShape}
    (he : e ∈ m.entries) : e.inp.WF Δ ∧ e.out.WF Δ := by
  obtain ⟨n, s⟩ := m
  cases n with | zero => simp [entries] at he | succ n
  cases s with
  | lam A g =>
    simp only [entries, Shape.graph, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have ⟨_, _, hi, ho⟩ := hw.2.2.1.1 e₀ he₀
    exact ⟨hi, ho⟩
  | _ => simp [entries, Shape.graph] at he

theorem TShape.follow_wf {Δ : List VExpr} : ∀ {m : TShape} {path : List Nat}
    {es : List (Entry TShape)}, m.WF Δ → m.follow path = some es →
      ∀ e ∈ es, e.inp.WF Δ ∧ e.out.WF Δ
  | _, [], _, _, h => by cases h; simp
  | m, i :: is, es, hw, h => by
    cases he : m.entries[i]? with
    | none => simp [follow, he] at h
    | some e =>
      simp only [follow, he] at h
      obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.1 h
      have hew := entries_wf hw (List.mem_of_getElem? he)
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hew
      · exact follow_wf hew.2 h' e' he'

/-- A path through a lifted shape is one through the shape, its entries lifted. -/
theorem TShape.follow_lift : ∀ {m : TShape} {K : Nat} {path : List Nat}
    {es' : List (Entry TShape)}, m.1 ≤ K → (m.lift K).follow path = some es' →
    ∃ es, m.follow path = some es ∧ List.Forall₂ (fun e e' : Entry TShape =>
      ∃ j, e.inp.1 ≤ j ∧ e.out.1 ≤ j ∧ e' = ⟨e.tm, e.inp.lift j, e.out.lift j⟩) es es'
  | _, _, [], _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | m, K, i :: is, es', hK, h => by
    cases K with
    | zero => simp [follow, TShape.lift, entries] at h
    | succ k =>
      cases he : m.entries[i]? with
      | none => simp [follow, entries_lift hK, he] at h
      | some e =>
        simp only [follow, entries_lift hK, List.getElem?_map, he, Option.map_some] at h
        obtain ⟨es'', h', rfl⟩ := Option.map_eq_some_iff.1 h
        have hl := entries_level (List.mem_of_getElem? he)
        obtain ⟨es, hes, hrel⟩ := follow_lift (m := e.out) (K := k) (by omega) h'
        refine ⟨e :: es, ?_, .cons ⟨k, by omega, by omega, rfl⟩ hrel⟩
        simp [follow, he, hes]

theorem Shape.graph_join_of_compat {Δ : List VExpr} {n} {x y : Shape (n+1)}
    (hc : x.Compat Δ y) : (x.join y).graph = x.graph ++ y.graph := by
  cases x <;> cases y <;> first | rfl | (cases hc; done) | simp [Shape.join, Shape.graph]

/-- The entries of a join of compatible shapes are the two lifted shapes' entries. -/
theorem TShape.entries_join_of_compat {Δ : List VExpr} {a b : TShape} (hc : a.Compat Δ b) :
    (a.join b).entries = (a.lift (max a.1 b.1)).entries ++ (b.lift (max a.1 b.1)).entries := by
  have hc' : Shape.Compat Δ (a.2.lift (max a.1 b.1)) (b.2.lift (max a.1 b.1)) := hc
  show TShape.entries ⟨max a.1 b.1, _⟩ = TShape.entries ⟨max a.1 b.1, _⟩ ++
    TShape.entries ⟨max a.1 b.1, _⟩
  generalize a.2.lift (max a.1 b.1) = x at hc'
  generalize b.2.lift (max a.1 b.1) = y at hc'
  generalize max a.1 b.1 = K at x y hc'
  cases K with
  | zero => rfl
  | succ K => simp only [entries, Shape.graph_join_of_compat hc', List.map_append]

/-- A path through a join of compatible shapes is one through one of the two, lifted. -/
theorem TShape.follow_join {Δ : List VExpr} {a b : TShape} (hc : a.Compat Δ b) {i : Nat}
    {is : List Nat} {es : List (Entry TShape)} (h : (a.join b).follow (i :: is) = some es) :
    (i < (a.lift (max a.1 b.1)).entries.length ∧
      (a.lift (max a.1 b.1)).follow (i :: is) = some es) ∨
    ((a.lift (max a.1 b.1)).entries.length ≤ i ∧
      (b.lift (max a.1 b.1)).follow ((i - (a.lift (max a.1 b.1)).entries.length) :: is) =
        some es) := by
  by_cases hi : i < (a.lift (max a.1 b.1)).entries.length
  · refine .inl ⟨hi, ?_⟩
    simp only [follow, entries_join_of_compat hc, List.getElem?_append_left hi] at h ⊢
    exact h
  · refine .inr ⟨Nat.le_of_not_lt hi, ?_⟩
    simp only [follow, entries_join_of_compat hc,
      List.getElem?_append_right (Nat.le_of_not_lt hi)] at h ⊢
    exact h

theorem Forall₂.append_single_inv {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {pre : List β} {e : β}, List.Forall₂ R l (pre ++ [e]) →
      ∃ pre₀ e₀, l = pre₀ ++ [e₀] ∧ List.Forall₂ R pre₀ pre ∧ R e₀ e
  | _, [], _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _, _ :: _, _, .cons h t =>
    let ⟨pre₀, e₀, he, h1, h2⟩ := append_single_inv t
    ⟨_ :: pre₀, e₀, by rw [he]; rfl, .cons h h1, h2⟩

theorem Valuation.ofList_le {Δ : List VExpr} {xs xs' : List TShape}
    (h : List.Forall₂ (TShape.LE Δ) xs xs') (i : Nat) :
    (Valuation.ofList xs i).LE Δ (Valuation.ofList xs' i) := by
  have hr : List.Forall₂ (TShape.LE Δ) xs.reverse xs'.reverse := by
    clear i; induction h with
    | nil => exact .nil
    | cons hab _ ih => simpa using Forall₂.append_single ih hab
  simp only [Valuation.ofList]
  generalize xs.reverse = ys at hr
  generalize xs'.reverse = ys' at hr
  clear h
  induction hr generalizing i with
  | nil => exact .refl (TShape.WF.bot (n := 0))
  | cons hab _ ih => cases i with | zero => exact hab | succ i => exact ih i

theorem TShape.follow_subst_full {m : TShape} {τ : Subst} {path : List Nat}
    {es : List (Entry TShape)} (h : (m.subst τ).follow path = some es) :
    ∃ es₀, m.follow path = some es₀ ∧ es = es₀.map (Entry.substT τ) := by
  rw [follow_subst] at h
  obtain ⟨L, hL, he⟩ := Option.map_eq_some_iff.1 h
  exact ⟨L, hL, he.symm⟩

theorem getLast_getD_map {α β : Type _} {f : α → β} {l : List α} {a : α} {b : β} (h : f a = b) :
    (l.map f).getLast?.getD b = f (l.getLast?.getD a) := by
  rw [List.getLast?_map]; cases l.getLast? <;> simp [h]

theorem fieldSlots_subst {τ : Subst} : ∀ {x : TShape},
    fieldSlots (x.subst τ) = (fieldSlots x).map (·.subst τ)
  | ⟨0, _⟩ => by rename_i s; cases s <;> rfl
  | ⟨_+1, s⟩ => by
    cases s with
    | ctor _ _ _ _ fv =>
      show List.map _ (List.map _ fv) = List.map _ (List.map _ fv)
      rw [List.map_map, List.map_map]; rfl
    | _ => rfl

theorem leafOut_map {τ : Subst} (es : List (Entry TShape)) :
    leafOut (es.map (Entry.substT τ)) = (leafOut es).subst τ := by
  simp only [leafOut]
  rw [getLast_getD_map (a := Entry.dflt) (show Entry.substT τ Entry.dflt = Entry.dflt from rfl)]
  rfl

theorem iotaStage_map {d : VInductDecl} {τ : Subst} (ts fs : List VExpr) :
    iotaStage d (ts.map (·.subst τ)) (fs.map (·.subst τ)) = (iotaStage d ts fs).comp τ := by
  simp [iotaStage, VExpr.Subst.consList_comp, List.map_take]

theorem padSlots_map {m : Nat} {τ : Subst} (L : List TShape) :
    padSlots m (L.map (·.subst τ)) = (padSlots m L).map (·.subst τ) := by
  simp only [padSlots, List.map_take, List.map_append, List.map_replicate]
  rfl

theorem getD_map_bot {τ : Subst} {xs : List TShape} {k : Nat} :
    (xs.map (·.subst τ)).getD k TShape.bot = (xs.getD k TShape.bot).subst τ := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[k]? <;> rfl

theorem fieldVals_map {d : VInductDecl} {m : Nat} {src} {τ : Subst} (xs : List TShape) :
    fieldVals d m src (xs.map (·.subst τ)) = (fieldVals d m src xs).map (·.subst τ) := by
  cases src with
  | none =>
    simp only [fieldVals]
    rw [getLast_getD_map (a := TShape.bot) (b := TShape.bot)
      (show TShape.bot.subst τ = TShape.bot from rfl), fieldSlots_subst, padSlots_map]
  | some ixs =>
    simp only [fieldVals, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    cases o with
    | none => rfl
    | some i => simp only [Function.comp, Option.map_some, Option.getD_some]; exact getD_map_bot

theorem iotaList_map {d : VInductDecl} {m : Nat} {src} {τ : Subst} (xs : List TShape) :
    iotaList d m src (xs.map (·.subst τ)) = (iotaList d m src xs).map (·.subst τ) := by
  simp only [iotaList, fieldVals_map, List.map_append, List.map_take]

theorem iotaVal_map {d : VInductDecl} {m : Nat} {src} {τ : Subst} (xs : List TShape) :
    iotaVal d m src (xs.map (·.subst τ)) = (iotaVal d m src xs).subst τ := by
  simp only [iotaVal]
  rw [iotaList_map, Valuation.ofList_map]

theorem RecWitness.subst {Δ Θ : List VExpr} (hΘ : ⊢ Θ) {τ : Subst} (W : SubstEq Θ τ τ Δ)
    {d j Tj ls ts xs q c fs} (h : RecWitness Δ d j Tj ls ts xs q c fs) :
    RecWitness Θ d j Tj ls (ts.map (·.subst τ)) (xs.map (·.subst τ)) q c (fs.map (·.subst τ)) := by
  obtain ⟨hq, ⟨hrel, hne, k, lsc, psc, fl, fv, hx, hl⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨e1, e2, e3, e, he, hl⟩⟩ := h
  · refine ⟨hq, .inl ⟨hrel, hne, k, lsc, psc.map (·.subst τ), fl.map (·.subst τ),
      fv.map (Shape.subst · τ), ?_, ?_⟩⟩
    · rw [getLast_getD_map (a := TShape.bot) (b := TShape.bot)
      (show TShape.bot.subst τ = TShape.bot from rfl), hx]; rfl
    · have := hl.subst hΘ W; rwa [headPs_subst, List.map_take] at this
  rotate_left
  · refine ⟨hq, .inr (.inr ⟨e1, e2, e3, e.subst τ, by rw [List.getLast?_map, he]; rfl, ?_⟩)⟩
    have := hl.subst hΘ W
    rwa [headPs_subst, List.map_take, VExpr.projs_subst] at this
  · refine ⟨hq, .inr (.inl ⟨h1, h2, h3, by simpa using h4, ?_, fun i a b ha hb => ?_⟩)⟩
    · have := SubstEq.comp hΘ W h5
      simpa [VExpr.Subst.consList_comp, List.map_take] using this
    · rw [List.getElem?_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb
      have := (h6 i a b₀ ha hb₀).Lsubst hΘ W
      rwa [subst_consList_map, subst_consList_map, List.map_append, List.map_take, List.map_take] at this

theorem Interp.subst (H : Interp Δ Γ t σ ρ m) (hΘ : ⊢ Θ) (W : SubstEq Θ τ τ Δ) :
    Interp Θ Γ t (σ.comp τ) (ρ.subst τ) (m.subst τ) := by
  induction H generalizing Θ τ with
  | bot => simp only [TShape.subst_T, Shape.subst_bot]; exact .bot
  | bvar hlk h1 => exact .bvar hlk (h1.subst hΘ W)
  | sort h1 => exact .sort (by simpa using .subst hΘ W h1)
  | const h1 h2 _ h4 _ h6 h7 h8 ihb iha =>
    have h7' := h7.subst hΘ W
    rw [LModel.constType_subst h4] at h7'
    exact .const h1 h2 (ihb hΘ W) h4 (iha hΘ W) (h6.subst hΘ W) h7' (h8.subst hΘ W)
  | @indConst _ _ _ _ _ _ _ _ _ _ dom fcs h1 h2 h3 h4 h5 _ h7 _ h9 h10 ihd ihf =>
    have hlen_map {es : List (Entry TShape)} : (es.map (Entry.substT τ)).length = es.length :=
      List.length_map ..
    refine .indConst (dom := fun path => (dom path).subst τ) (fcs := fun path => (fcs path).subst τ)
      h1 h2 h3 ?_ (h5.subst hΘ W) (fun path pre e hf hl => ?_) (fun path pre e hf hl => ?_)
      (fun path es hf hl => ?_) (fun path es hf hl => ?_) (h10.subst hΘ W)
    · simpa using CurriedI.subst (CurriedIOut.true (Ts := [])) hΘ W h4
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      rw [hlen_map] at hl
      have := ihd path pre₀ e₀ hf₀ hl hΘ W
      rwa [List.length_map, pathStage_map, pathVal_map]
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      rw [hlen_map] at hl
      obtain ⟨hty, hsl⟩ := h7 path pre₀ e₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := ihf path es₀ hf₀ hl hΘ W
      rwa [pathStage_map, pathVal_map]
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      obtain ⟨hty, hle⟩ := h9 path es₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hle.subst hΘ W
      rw [← TShape.leafOf_subst] at this
      simpa [List.map_map, Function.comp_def, Entry.substT, TShape.subst, Shape.subst] using this
  | @ctorConst _ _ _ _ _ _ _ _ _ _ _ dom dcod h1 h2 h3 h4 h5 h6 h7 _ h9 _ h11 h12 ih ihc =>
    have hlen_map {es : List (Entry TShape)} : (es.map (Entry.substT τ)).length = es.length :=
      List.length_map ..
    refine .ctorConst (dom := fun path => (dom path).subst τ)
      (dcod := fun path => (dcod path).subst τ) h1 h2 h3 h4 h5 ?_ (h7.subst hΘ W)
      (fun path pre e hf => ?_) (fun path pre e hf => ?_) (fun path es hf hl => ?_)
      (fun path es hf hl => ?_) (h12.subst hΘ W)
    · simpa using CurriedI.subst (h1.curriedOut h4 h5 _) hΘ W h6
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      have := ih path pre₀ e₀ hf₀ hΘ W
      rwa [List.length_map, pathStage_map, pathVal_map]
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      obtain ⟨hty, hsl⟩ := h9 path pre₀ e₀ hf₀
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := ihc path es₀ hf₀ hl hΘ W
      rwa [pathStage_map, pathVal_map]
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      obtain ⟨hty, hsl⟩ := h11 path es₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rw [subst_subst, ← pathStage_map, ← TShape.leafOf_subst, subst_appN] at this
      simpa [List.map_map, Function.comp_def, Entry.substT, VExpr.subst, subst_appN] using this
  | @recConst _ _ _ _ _ _ _ _ _ _ dom dcod wq wc wf h1 h2 h3 h4 h5 h6 h7 _ h9 h10 _ _ h13 h14
      ihd ihl ihc =>
    have hlen_map {es : List (Entry TShape)} : (es.map (Entry.substT τ)).length = es.length :=
      List.length_map ..
    refine .recConst (dom := fun path => (dom path).subst τ) (dcod := fun path => (dcod path).subst τ)
      (wq := wq) (wc := wc) (wf := fun path => (wf path).map (·.subst τ)) h1 h2 h3 h4 h5 ?_
      (h7.subst hΘ W) (fun path pre e hf hl => ?_) (fun path pre e hf hl => ?_)
      (fun path es hf hl => ?_) (fun path es hf hl => ?_) (fun path es hf hl => ?_)
      (fun path es hf hl => ?_) (h14.subst hΘ W)
    · simpa using CurriedI.subst (CurriedIOut.true (Ts := [])) hΘ W h6
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      rw [hlen_map] at hl
      have := ihd path pre₀ e₀ hf₀ hl hΘ W
      rwa [List.length_map, pathStage_map, pathVal_map]
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      rw [hlen_map] at hl
      obtain ⟨hty, hsl⟩ := h9 path pre₀ e₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := (h10 path es₀ hf₀ hl).subst hΘ W
      simpa [List.map_map, Function.comp_def, Entry.substT] using this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := ihl path es₀ hf₀ hl hΘ W
      rw [← iotaStage_map, ← iotaVal_map, ← leafOut_map] at this
      simpa [List.map_map, Function.comp_def, Entry.substT] using this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := ihc path es₀ hf₀ hl hΘ W
      rwa [pathStage_map, pathVal_map]
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      obtain ⟨hty, hsl⟩ := h13 path es₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rw [subst_subst, subst_appN, ← pathStage_map, ← leafOut_map] at this
      simpa [List.map_map, Function.comp_def, Entry.substT, VExpr.subst] using this
  | quotConst h1 h2 h3 h4 h5 h6 =>
    exact .quotConst h1 h2 h3 (Curried.subst (h1.curriedOut h2 h3) hΘ W h4) (h5.subst hΘ W)
      (h6.subst hΘ W)
  | @mkConst _ _ _ _ _ _ _ dom h1 h2 h3 h4 h5 _ h7 h8 ih =>
    refine .mkConst (dom := fun path => (dom path).subst τ) h1 h2 h3 ?_ (h5.subst hΘ W)
      (fun path pre e hf => ?_) (fun path pre e hf => ?_) (h8.subst hΘ W)
    · simpa using CurriedI.subst (h1.mkCurriedOut h2 h3 _) hΘ W h4
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      have := ih path pre₀ e₀ hf₀ hΘ W
      rwa [List.length_map, pathStage_map, pathVal_map]
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      obtain ⟨hty, hsl⟩ := h7 path pre₀ e₀ hf₀
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
  | @liftConst _ _ _ _ _ _ _ _ dom dcod wa h1 h2 h3 h4 h5 h6 _ h8 h9 _ _ h12 h13 ihd ihl ihc =>
    have hlen_map {es : List (Entry TShape)} : (es.map (Entry.substT τ)).length = es.length :=
      List.length_map ..
    refine .liftConst (dom := fun path => (dom path).subst τ)
      (dcod := fun path => (dcod path).subst τ) (wa := fun path => (wa path).subst τ)
      h1 h2 h3 h4 ?_ (h6.subst hΘ W) (fun path pre e hf hl => ?_) (fun path pre e hf hl => ?_)
      (fun path es hf hl => ?_) (fun path es hf hl => ?_) (fun path es hf hl => ?_)
      (fun path es hf hl => ?_) (h13.subst hΘ W)
    · simpa using CurriedI.subst (CurriedIOut.true (Ts := [])) hΘ W h5
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      rw [hlen_map] at hl
      have := ihd path pre₀ e₀ hf₀ hl hΘ W
      rwa [List.length_map, pathStage_map, pathVal_map]
    · obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
      rw [hlen_map] at hl
      obtain ⟨hty, hsl⟩ := h8 path pre₀ e₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := (h9 path es₀ hf₀ hl).subst hΘ W
      simpa [List.map_map, Function.comp_def, Entry.substT] using this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := ihl path es₀ hf₀ hl hΘ W
      rw [← liftStage_map, ← Valuation.ofList_map, ← liftList_map, ← leafOut_map] at this
      simpa [List.map_map, Function.comp_def, Entry.substT] using this
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      have := ihc path es₀ hf₀ hl hΘ W
      rwa [pathStage_map, pathVal_map]
    · obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
      rw [hlen_map] at hl
      obtain ⟨hty, hsl⟩ := h12 path es₀ hf₀ hl
      refine ⟨hty.subst hΘ W, ?_⟩
      have := hsl.subst hΘ W
      rw [subst_subst, subst_appN, ← pathStage_map, ← leafOut_map] at this
      simpa [List.map_map, Function.comp_def, Entry.substT, VExpr.subst] using this
  | app _ _ hev h1 hty ihF iha =>
    have hev' := hev.subst hΘ W
    rw [subst_subst] at hev'
    exact .app (ihF hΘ W) (iha hΘ W) hev' (h1.subst hΘ W) (hty.subst W)
  | lam _ hd hwf hNV _ h1 hAt ihA ihbody =>
    have hwf' := hwf.subst hΘ W; have h1' := h1.subst hΘ W
    rw [Shape.subst, subst_subst] at hwf'
    simp only [TShape.subst_T, TShape.subst, Shape.subst, subst_subst] at h1'
    refine .lam (ihA hΘ W) (hd.subst hΘ W) hwf' (fun e' he' => ?_) (fun e' he' => ?_) h1' hAt
    · obtain ⟨e, he, rfl⟩ := ShapeFun.mem_subst.1 he'
      exact (hNV e he).subst hΘ W
    · obtain ⟨e, he, rfl⟩ := ShapeFun.mem_subst.1 he'
      have := ihbody e he hΘ W
      rwa [Subst.cons_comp, Valuation.subst_push, TShape.subst_T] at this
  | forallE _ hd hwf hNV _ h1 hAt hBt ihA ihbody =>
    have hwf' := hwf.subst hΘ W
    have h1' := h1.subst hΘ W
    simp only [TShape.subst_T, TShape.subst, Shape.subst, subst_subst, ← Subst.comp_lift] at hwf' h1'
    refine .forallE (ihA hΘ W) (hd.subst hΘ W) hwf'
      (fun e' he' => ?_) (fun e' he' => ?_) h1' hAt hBt
    · obtain ⟨e, he, rfl⟩ := ShapeFun.mem_subst.1 he'
      exact (hNV e he).subst hΘ W
    · obtain ⟨e, he, rfl⟩ := ShapeFun.mem_subst.1 he'
      have := ihbody e he hΘ W
      rwa [Subst.cons_comp, Valuation.subst_push, TShape.subst_T] at this
  | proj _ hy hc h1 ih =>
    refine .proj (ih hΘ W) (by rw [TShape.fields_subst, List.getElem?_map, hy]; rfl) ?_
      (h1.subst hΘ W)
    intro cn ls ps d t T c he hcs
    rw [TShape.ctorHead_subst, Option.map_eq_some_iff] at he
    obtain ⟨⟨cn₀, ls₀, ps₀⟩, he₀, he⟩ := he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact hc _ _ _ d t T c he₀ hcs

/-! ## Weakening

`popl27`'s `weak'_iff`, in the direction that builds.  A renaming `l` of the
term is matched by a stage `σ'` and valuation `ρ'` that agree with `σ` and
`ρ` along it; the labels are then literally the same terms, since
`(t.lift' l).subst σ' = t.subst σ` once `σ = σ' ∘ l`. -/

theorem Interp.weak' {Δ : List VExpr} {Γ t σ' ρ m l} (hΓ : ⊢ Γ)
    (H : Interp Δ Γ t (σ'.lift_l l) ρ m)
    {Γ' ρ'} (WΓ : Ctx.Lift' l Γ Γ') (hρ : ∀ i, ρ i = ρ' (l.liftVar i)) :
    Interp Δ Γ' (t.lift' l) σ' ρ' m := by
  generalize hσ : σ'.lift_l l = σ at H
  induction H generalizing Γ' l σ' ρ' with subst hσ
  | bot => exact .bot
  | bvar hlk h1 => exact .bvar (hlk.weak' WΓ) (hρ _ ▸ h1)
  | sort h1 => exact .sort h1
  | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
  | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
  | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
  | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | app _ _ hev h1 hty ihF iha =>
    rw [← subst_lift'] at hev
    exact .app (ihF hΓ WΓ hρ rfl) (iha hΓ WΓ hρ rfl) hev h1 (hty.weak' hΓ WΓ)
  | lam _ hd hwf hNV _ h1 hAt ihA ihbody =>
    rw [← subst_lift'] at hwf h1
    obtain ⟨u, hA⟩ := hAt
    refine .lam (ihA hΓ WΓ hρ rfl) hd hwf hNV (fun e he => ?_) h1 ⟨u, hA.Lweak' WΓ⟩
    refine ihbody e he ⟨hΓ, _, hA⟩ (l := l.cons) WΓ.cons (fun i => ?_) Subst.lift_l_cons_l.symm
    cases i <;> simp_all [Valuation.push]
  | forallE _ hd hwf hNV _ h1 hAt hBt ihA ihbody =>
    rw [Subst.lift_l_lift, ← subst_lift', ← subst_lift'] at hwf h1
    obtain ⟨u, hA⟩ := hAt
    obtain ⟨v, hB⟩ := hBt
    refine .forallE (ihA hΓ WΓ hρ rfl) hd hwf hNV (fun e he => ?_) h1 ⟨u, hA.Lweak' WΓ⟩
      ⟨v, hB.Lweak' WΓ.cons⟩
    refine ihbody e he ⟨hΓ, _, hA⟩ (l := l.cons) WΓ.cons (fun i => ?_) Subst.lift_l_cons_l.symm
    cases i <;> simp_all [Valuation.push]
  | proj _ hy hc h1 ih => exact .proj (ih hΓ WΓ hρ rfl) hy hc h1

/-- **Substitution in the term, the constructive direction.**  An
approximant of `t` at the composed stage, under a valuation whose slots
approximate the `θ i`, is an approximant of `t[θ]`.  `popl27`'s
`LE_Interp.subst` in the direction that needs no directedness: every
clause is rebuilt verbatim, with `subst_subst` for the labels and
`Interp.weak'` for the slot a binder adds. -/
theorem Interp.of_substTerm {Δ Γ : List VExpr} {t : VExpr} {τ ρ' m} (hΔ : ⊢ Δ)
    (H : Interp Δ Γ t τ ρ' m) {Γ' : List VExpr} {θ σ ρ} (hΓ' : ⊢ Γ')
    (Wθ : SubstEq Γ' θ θ Γ) (hτ : τ = θ.comp σ)
    (hθ : ∀ {{i A'}}, Lookup Γ i A' → Interp Δ Γ' (θ i) σ ρ (ρ' i)) :
    Interp Δ Γ' (t.subst θ) σ ρ m := by
  induction H generalizing Γ' θ σ ρ with
  | bot => exact .bot
  | bvar hlk h1 => exact (hθ hlk).mono hΔ h1
  | sort h1 => exact .sort h1
  | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
  | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
  | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
  | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | app _ _ hev h1 hty ihF iha =>
    subst hτ
    rw [← subst_subst] at hev
    exact .app (ihF hΓ' Wθ rfl hθ) (iha hΓ' Wθ rfl hθ) hev h1 (hty.substTerm Wθ)
  | @lam _ _ _ _ _ _ _ A _ hA hd hwf hNV hbody h1 hAt ihA ihbody =>
    subst hτ
    rw [← subst_subst] at hwf h1
    obtain ⟨u, hAty⟩ := hAt
    have hAθ : Γ' ⊢ A.subst θ ≡ A.subst θ : .sort u := hAty.Lsubst hΓ' Wθ
    refine .lam (ihA hΓ' Wθ rfl hθ) hd hwf hNV (fun e he => ?_) h1 ⟨u, hAθ⟩
    refine ihbody e he ⟨hΓ', _, hAθ⟩ (Wθ.lift hAty) Subst.lift_comp_cons.symm
      (fun {_ _} hlk => ?_)
    cases hlk with
    | zero => exact .bvar .zero (.refl (hwf.2.2.1.1 e he).2.2.1)
    | succ hlk =>
      show Interp Δ _ (θ _).lift _ _ _
      rw [lift_eq_lift']
      exact weak' (l := .skip .refl) (σ' := σ.cons e.tm) (ρ' := ρ.push e.inp.T) hΓ' (hθ hlk)
        (.skip .refl) (fun _ => rfl)
  | @forallE _ _ _ _ _ _ _ A B hA hd hwf hNV hbody h1 hAt hBt ihA ihbody =>
    subst hτ
    rw [Subst.comp_lift, ← subst_subst, ← subst_subst] at hwf h1
    obtain ⟨u, hAty⟩ := hAt
    obtain ⟨v, hBty⟩ := hBt
    have hAθ : Γ' ⊢ A.subst θ ≡ A.subst θ : .sort u := hAty.Lsubst hΓ' Wθ
    have hΓ'A : ⊢ (A.subst θ :: Γ') := ⟨hΓ', _, hAθ⟩
    refine .forallE (ihA hΓ' Wθ rfl hθ) hd hwf hNV (fun e he => ?_) h1
      ⟨u, hAθ⟩ ⟨v, hBty.Lsubst hΓ'A (Wθ.lift hAty)⟩
    refine ihbody e he hΓ'A (Wθ.lift hAty) Subst.lift_comp_cons.symm (fun {_ _} hlk => ?_)
    cases hlk with
    | zero => exact .bvar .zero (.refl (hwf.2.2.2.1.1 e he).2.2.1)
    | succ hlk =>
      show Interp Δ _ (θ _).lift _ _ _
      rw [lift_eq_lift']
      exact weak' (l := .skip .refl) (σ' := σ.cons e.tm) (ρ' := ρ.push e.inp.T) hΓ' (hθ hlk)
        (.skip .refl) (fun _ => rfl)
  | proj _ hy hc h1 ih => subst hτ; exact .proj (ih hΓ' Wθ rfl hθ) hy hc h1

/-- **Strengthening along a renaming**, the direction `Interp.weak'` does
not give.  With the labels' typings in the clauses this is no longer a
statement about raw terms: moving an interpretation into a *smaller*
context means moving its typings there, and the syntax has weakening but
not strengthening.  So the lemma is indexed by a typing of the term in
the small context, and the induction runs on that — the same shape as
`IsDefEq.stage`, and for the same reason.

`popl27` proves the raw version by casing on the term at each step; here
each case of the *typing* supplies the premises the clause needs. -/
theorem Interp.unweak {Δ : List VExpr} (hΔ : ⊢ Δ) {t : VExpr} {Γ Γ' : List VExpr} {l σ' ρ ρ' m T}
    (hΓ : ⊢ Γ) (hAnn : Γ ⊢ t : T) (WΓ : Ctx.Lift' l Γ Γ') (hd : SubstEq Δ σ' σ' Γ')
    (hρ : ∀ i, ρ i = ρ' (l.liftVar i)) (H : Interp Δ Γ' (t.lift' l) σ' ρ' m) :
    Interp Δ Γ t (σ'.lift_l l) ρ m := by
  induction t generalizing Γ Γ' l σ' ρ ρ' m T with
  | bvar i =>
    cases H with | bot => exact .bot | bvar _ hle
    obtain ⟨_, hlk⟩ := hAnn.bvar_regular hΓ (.inl rfl)
    exact .bvar hlk (hρ _ ▸ hle)
  | sort u => cases H with | bot => exact .bot | sort hle => exact .sort hle
  | const c ls =>
    cases H with
    | bot => exact .bot
    | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
    | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
    | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
    | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | proj s k e ih =>
    obtain ⟨_, hAe⟩ := hAnn.proj_regular hΓ (.inl rfl)
    cases H with
    | bot => exact .bot
    | proj hx hy hc hle => exact .proj (ih hΓ hAe WΓ hd hρ hx) hy hc hle
  | app F a ihF iha =>
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := hAnn.app_regular hΓ (.inl rfl)
    cases H with | bot => exact .bot | app hF hx hev hle hty
    rw [subst_lift'] at hev
    exact .app (ihF hΓ hAF WΓ hd hρ hF) (iha hΓ hAa WΓ hd hρ hx) hev hle (hty.unweak WΓ hd)
  | lam A b ihA ihb =>
    obtain ⟨⟨u, hA⟩, _, hAb⟩ := hAnn.lam_regular hΓ (.inl rfl)
    have hAA := hA
    cases H with | bot => exact .bot | lam hAint hdty hwf hNV hbody hle
    simp only [subst_lift'] at hwf hle
    have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hA⟩
    refine .lam (ihA hΓ hAA WΓ hd hρ hAint) hdty hwf hNV (fun e he => ?_) hle ⟨u, hA⟩
    have htm : Δ ⊢ e.tm : (A.lift' l).subst σ' := by
      rw [subst_lift']
      exact (hwf.2.2.1.1 e he).2.1
    have hd' : SubstEq Δ (σ'.cons e.tm) (σ'.cons e.tm) (A.lift' l :: Γ') :=
      .cons hd (hA.Lweak' WΓ) htm
    rw [Subst.lift_l_cons_l]
    exact ihb hΓA hAb WΓ.cons hd' (fun i => by cases i <;> simp_all [Valuation.push]) (hbody e he)
  | forallE A B ihA ihB =>
    obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.forallE_regular (.inl rfl)
    have hAA := hA
    have hAB := hB
    cases H with | bot => exact .bot | forallE hAint hdty hwf hNV hbody hle
    simp only [subst_lift', ← Subst.lift_l_lift] at hwf hle
    have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hA⟩
    refine .forallE (ihA hΓ hAA WΓ hd hρ hAint) hdty hwf hNV (fun e he => ?_) hle
      ⟨u, hA⟩ ⟨v, hB⟩
    have htm : Δ ⊢ e.tm : (A.lift' l).subst σ' := by
      have := (hwf.2.2.2.1.1 e he).2.1
      first | exact this | (rw [subst_lift']; exact this)
    have hd' : SubstEq Δ (σ'.cons e.tm) (σ'.cons e.tm) (A.lift' l :: Γ') :=
      .cons hd (hA.Lweak' WΓ) htm
    rw [Subst.lift_l_cons_l]
    exact ihB hΓA hAB WΓ.cons hd' (fun i => by cases i <;> simp_all [Valuation.push]) (hbody e he)

/-! ## A telescope weakened past binders at its base -/

theorem Subst.consList_append_lift_l (ps is : List VExpr) :
    (Subst.dflt.consList (ps ++ is)).lift_l (.skipN .refl is.length) = Subst.dflt.consList ps := by
  funext i
  simp only [Subst.lift_l, Lift.liftVar_skipN, Subst.consList_append]
  exact Subst.consList_ge _ is _

theorem Valuation.ofList_append_skip (xs ys : List TShape) (i : Nat) :
    Valuation.ofList xs i = Valuation.ofList (xs ++ ys) ((Lift.skipN .refl ys.length).liftVar i) := by
  simp only [Valuation.ofList, Lift.liftVar_skipN, List.reverse_append]
  rw [List.getElem?_append_right (by simp [Lift.liftVar])]
  simp [Lift.liftVar]

/-- **A telescope weakened past `Is`**, at a stage and valuation extended along `Is`, has the
approximants it has before. -/
theorem Interp.liftN_base {Δ Ps Is : List VExpr} (hPs : ⊢ Ps.reverse) {X : VExpr}
    {ps is : List VExpr} {xs ys : List TShape} {m : TShape} (his : is.length = Is.length)
    (hys : ys.length = Is.length)
    (H : Interp Δ Ps.reverse X (Subst.dflt.consList ps) (Valuation.ofList xs) m) :
    Interp Δ (Is.reverse ++ Ps.reverse) (X.liftN Is.length) (Subst.dflt.consList (ps ++ is))
      (Valuation.ofList (xs ++ ys)) m := by
  rw [← Subst.consList_append_lift_l ps is, his] at H
  have W : Ctx.Lift' (.skipN .refl Is.length) Ps.reverse (Is.reverse ++ Ps.reverse) :=
    Ctx.liftN_iff_lift'.1 (Ctx.LiftN.zero (n := Is.length) Is.reverse (by simp))
  have := H.weak' hPs W (ρ' := Valuation.ofList (xs ++ ys))
    (fun i => by rw [← hys]; exact Valuation.ofList_append_skip xs ys i)
  rwa [show (Lift.skipN .refl Is.length) = Lift.consN (.skipN .refl Is.length) 0 from rfl,
    VExpr.lift'_consN_skipN] at this

/-- **And back**, given a typing of the telescope before the weakening. -/
theorem Interp.of_liftN_base {Δ Ps Is : List VExpr} (hΔ : ⊢ Δ) (hPs : ⊢ Ps.reverse)
    {X T : VExpr} (hX : Ps.reverse ⊢ X : T) {ps is : List VExpr} {xs ys : List TShape}
    {m : TShape} (his : is.length = Is.length) (hys : ys.length = Is.length)
    (W : SubstEq Δ (Subst.dflt.consList (ps ++ is)) (Subst.dflt.consList (ps ++ is))
      (Is.reverse ++ Ps.reverse))
    (H : Interp Δ (Is.reverse ++ Ps.reverse) (X.liftN Is.length) (Subst.dflt.consList (ps ++ is))
      (Valuation.ofList (xs ++ ys)) m) :
    Interp Δ Ps.reverse X (Subst.dflt.consList ps) (Valuation.ofList xs) m := by
  have WL : Ctx.Lift' (.skipN .refl Is.length) Ps.reverse (Is.reverse ++ Ps.reverse) :=
    Ctx.liftN_iff_lift'.1 (Ctx.LiftN.zero (n := Is.length) Is.reverse (by simp))
  rw [← VExpr.lift'_consN_skipN (k := 0)] at H
  have := Interp.unweak hΔ hPs hX WL W
    (fun i => by rw [← hys]; exact Valuation.ofList_append_skip xs ys i) H
  rwa [← his, Subst.consList_append_lift_l] at this

/-- **Stage invariance.**  The interpretation depends on its stage only up
to definitional equality.  `popl27` needs no such lemma, its shapes carrying
no labels; intgrah gets it from the quotient, two definitionally
equal substitutions being the *same* morphism of `Ctx`.

Here every clause carries what its own labels need to move: a binder's
annotation is typed in `Γ` (so `IsDefEq.subst'` moves its label), and an
`app`'s query is `Stable` at the shape's label — which is exactly the
equation `TEvaluates.mono` asks for, and the one thing no typing in `Γ`
could supply, the label being a term of `Δ`.

So the induction is structural in the term, with the subject's typing
inverted a layer at a time (`Basic.lean`) for the annotations. -/
theorem Interp.stage {Δ : List VExpr} (hΔ : ⊢ Δ) {t : VExpr} {Γ : List VExpr} {σ σ₂ ρ m T}
    (hΓ : ⊢ Γ) (hAnn : Γ ⊢ t : T) (W : SubstEq Δ σ σ₂ Γ) (H : Interp Δ Γ t σ ρ m) :
    Interp Δ Γ t σ₂ ρ m := by
  induction t generalizing Γ σ σ₂ ρ m T with
  | bvar i => cases H with | bot => exact .bot | bvar hlk hle => exact .bvar hlk hle
  | sort u => cases H with | bot => exact .bot | sort hle => exact .sort hle
  | const c ls =>
    cases H with
    | bot => exact .bot
    | const h1 h2 h3 h4 h5 h6 h7 h8 => exact .const h1 h2 h3 h4 h5 h6 h7 h8
    | indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .indConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    | ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact .ctorConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    | recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      exact .recConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    | quotConst h1 h2 h3 h4 h5 h6 => exact .quotConst h1 h2 h3 h4 h5 h6
    | mkConst h1 h2 h3 h4 h5 h6 h7 h8 => exact .mkConst h1 h2 h3 h4 h5 h6 h7 h8
    | liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      exact .liftConst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | proj s k e ih =>
    obtain ⟨_, hAe⟩ := hAnn.proj_regular hΓ (.inl rfl)
    cases H with
    | bot => exact .bot
    | proj hx hy hc hle => exact .proj (ih hΓ hAe W hx) hy hc hle
  | app F a ihF iha =>
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := hAnn.app_regular hΓ (.inl rfl)
    cases H with | bot => exact .bot | app hF hx hev hle hty
    have heq := hty.move hΔ W
    refine .app (ihF hΓ hAF W hF) (iha hΓ hAa W hx) ?_ hle (hty.stage W)
    have ⟨_, hA'⟩ := heq.LisType hΔ
    exact hev.mono hΔ ⟨.refl hA', heq⟩ (.refl hx.wf)
  | lam A b ihA ihb =>
    obtain ⟨⟨u, hA⟩, _, hAb⟩ := hAnn.lam_regular hΓ (.inl rfl)
    have hAA := hA
    have hAσ : TyEq Δ (A.subst σ) (A.subst σ₂) := .step (hA.Lsubst' hΔ W)
    cases H with | bot => exact .bot | @lam _ _ _ _ _ _ _ _ _ hAint hdty hwf hNV hbody hle _
    refine .lam (ihA hΓ hAA W hAint) hdty ⟨hwf.1, hwf.2.1, hwf.2.2.1.retype hAσ, hAσ.refl_r⟩ hNV
      (fun e he => ?_) ?_ ⟨u, hA⟩
    · have W' : SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) :=
        .cons W hA (hwf.2.2.1.1 e he).2.1
      exact ihb ⟨hΓ, _, hA⟩ hAb W' (hbody e he)
    exact hle.trans hΔ (TShape.LE.T.2 ⟨.refl hwf.2.2.1, hwf.1, hwf.2.1, hAσ, hwf.2.2.2⟩)
  | forallE A B ihA ihB =>
    obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.forallE_regular (.inl rfl)
    have hAA := hA
    have hAB := hB
    have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hA⟩
    have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.Lsubst' hΔ W
    have hBσ : A.subst σ :: Δ ⊢ B.subst σ.lift ≡ B.subst σ₂.lift : .sort v :=
      hB.Lsubst' (Θ := A.subst σ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hA)
    cases H with | bot => exact .bot | forallE hAint hdty hwf hNV hbody hle
    refine .forallE (ihA hΓ hAA W hAint) hdty ?_ hNV (fun e he => ?_) ?_ ⟨u, hA⟩ ⟨v, hB⟩
    · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.LdefeqDF_l hBσ).hasType.2⟩, ?_, ?_, trivial⟩
      · exact hwf.2.2.1.conv (.step hAσ.symm)
      refine (hwf.2.2.2.1.forget.retype (.step hAσ)).name fun e he => ?_
      refine (hwf.2.2.2.1.canon e he).conv (.step (u := v) ?_)
      exact VEnv.IsDefEq.LinstDF hΔ (hAσ.LdefeqDF_l hBσ).symm
        (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
    · have W' : SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) :=
        .cons W hA (hwf.2.2.2.1.1 e he).2.1
      exact ihB hΓA hAB W' (hbody e he)
    exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨.step hAσ, .step hBσ⟩, .refl hwf.2.2.1.forget,
      .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)

/-- Collect a per-element existential into a list of pairs. -/
theorem List.exists_pairs {α β : Type _} {P : α → β → Prop} {g : List α}
    (h : ∀ e ∈ g, ∃ c, P e c) :
    ∃ g₀ : List (α × β), g₀.map Prod.fst = g ∧ ∀ p ∈ g₀, P p.1 p.2 := by
  induction g with | nil => exact ⟨[], rfl, by simp⟩ | cons e g ih
  obtain ⟨c, hc⟩ := h e (by simp)
  obtain ⟨g₀, hmap, hall⟩ := ih (fun e' he' => h e' (by simp [he']))
  refine ⟨(e, c) :: g₀, by simp [hmap], fun p hp => ?_⟩
  match List.mem_cons.1 hp with
  | .inl h => exact h ▸ hc
  | .inr h => exact hall p h

/-- **`Named` survives lowering the subject**, `lift_subject`'s converse: a lifted query reads
the codes the unlifted one does, and lifted entries lower one level down. -/
theorem TShape.Named.lower_subject {Δ : List VExpr} (hΔ : ⊢ Δ) {o} {d x' : TShape}
    (h : d.Named Δ x' o) : ∀ {x : TShape} {k}, x.1 ≤ k → x' = x.lift k → d.Named Δ x o := by
  induction h with
  | base hnb hty hc =>
    intro x k hk e; subst e
    exact .base hnb (TShape.HasType.lower_subject (y := x.2) hΔ hk hty)
      ((Shape.lift_wf (s := x.2) hk).1 hc)
  | @pi o n A B d₀ f x' cs hty hent hin hev hout ihin ihout =>
    intro x k hk e; subst e
    have hwx : x.WF Δ := (Shape.lift_wf (s := x.2) hk).1 (TShape.HasType.wf hty).1
    have hty' := TShape.HasType.lower_subject (y := x.2) hΔ hk hty
    cases k with
    | zero =>
      have e : x.lift 0 = x := by
        obtain ⟨m, s⟩ := x
        obtain rfl : m = 0 := by simpa using hk
        show (⟨0, s.lift 0⟩ : TShape) = _; rw [Shape.lift_self]
      rw [e] at hent hty
      exact .pi hty hent hin hev hout
    | succ k =>
    have hent' := TShape.entries_lift (x := x) hk
    -- each entry is the lift of one of the unlifted shape's
    have key : ∀ e ∈ x.entries, ∃ c,
        TEvaluates Δ f A e.tm e.inp c ∧ Named Δ c e.out (o.map fun t => VExpr.app t e.tm) := by
      intro e he
      have hfe : (⟨e.tm, e.inp.lift k, e.out.lift k⟩ : Entry TShape) ∈ cs.map (·.1) := by
        rw [← hent, hent']; exact List.mem_map_of_mem he
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hfe
      have hlv := TShape.entries_level he
      have hwe := TShape.entries_wf hwx he
      refine ⟨p.2, ?_, ?_⟩
      · have := hev p hp
        rw [hpe] at this
        exact this.mono_inp hΔ (TShape.lift_le_self hΔ (x := e.inp.2) (by omega) hwe.1)
      · have := ihout p hp (x := e.out) (k := k) (by omega) (by rw [hpe])
        rwa [hpe] at this
    obtain ⟨cs₀, hmap, hall⟩ := List.exists_pairs key
    refine .pi (cs := cs₀) hty' hmap.symm (fun p hp => ?_) (fun p hp => (hall p hp).1)
      (fun p hp => (hall p hp).2)
    have he : p.1 ∈ x.entries := by rw [← hmap]; exact List.mem_map_of_mem hp
    have hlv := TShape.entries_level he
    have hfe : (⟨p.1.tm, p.1.inp.lift k, p.1.out.lift k⟩ : Entry TShape) ∈ cs.map (·.1) := by
      rw [← hent, hent']; exact List.mem_map_of_mem he
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hfe
    have := ihin q hq (x := p.1.inp) (k := k) (by omega) (by rw [hqe])
    rwa [hqe] at this
  | @ind o n s ls as fc x' qs hty hc hlen hreach hnamed hpn ihnamed =>
    intro x k hk e; subst e
    have hwx : x.WF Δ := (Shape.lift_wf (s := x.2) hk).1 (TShape.HasType.wf hty).1
    have hty' := TShape.HasType.lower_subject (y := x.2) hΔ hk hty
    have hc' : x.WF Δ o := (Shape.lift_wf (s := x.2) hk).1 hc
    cases k with
    | zero =>
      have e : x.lift 0 = x := by
        obtain ⟨m, s⟩ := x
        obtain rfl : m = 0 := by simpa using hk
        show (⟨0, s.lift 0⟩ : TShape) = _; rw [Shape.lift_self]
      rw [e] at hty hc hlen hreach hnamed hpn
      exact .ind hty hc hlen hreach hnamed hpn
    | succ k =>
    have hf := TShape.fields_lift (x := x) hk
    have hl := TShape.fieldLabels_lift (x := x) hk
    have hh := TShape.ctorHead_lift (x := x) hk
    have hfw := TShape.fields_wf hwx
    refine .ind hty' hc' (by rw [hlen, hf, List.length_map]) ?_ ?_
      (fun t ht => (hpn t ht).congr hh.symm hl.symm)
    · intro cn ls' ps d' t T c he hcs h1 i y q l hy hq hl'
      have hy' : (x.lift (k+1)).fields[i]? = some (y.lift k) := by
        rw [hf, List.getElem?_map, hy]; rfl
      obtain ⟨hR, hD⟩ := hreach cn ls' ps d' t T c (hh ▸ he) hcs h1 i _ q l hy' hq (hl ▸ hl')
      rw [hl] at hR hD
      refine ⟨?_, fun hb => hD fun h => hb ?_⟩
      · rw [hf, ← List.map_take] at hR
        refine hR.mono_inp hΔ (Forall₂.map_left_self fun z hz => ?_)
        obtain ⟨hzw, hzl⟩ := hfw z (List.mem_of_mem_take hz)
        exact TShape.lift_le_self hΔ (x := z.2) (by omega) hzw
      · obtain ⟨hyw, hyl⟩ := hfw _ (List.mem_of_getElem? hy)
        have h' : (y.2.lift k) = Shape.bot := h
        refine Shape.WF.eq_bot_of_isBot hyw ((Shape.lift_isBot (m := k) (s := y.2) (by omega)).1 ?_)
        rw [h']; cases k <;> trivial
    · intro cn ls' ps d' t T c he hcs h1 i y q l hy hq hl'
      have hy' : (x.lift (k+1)).fields[i]? = some (y.lift k) := by
        rw [hf, List.getElem?_map, hy]; rfl
      have hyl := (hfw y (List.mem_of_getElem? hy)).2
      exact ihnamed cn ls' ps d' t T c (hh ▸ he) hcs h1 i _ q l hy' hq (hl ▸ hl')
        (x := y) (k := k) (by omega) rfl

/-! ### Merging valuations

The forward direction of term substitution reads one valuation out of
each subderivation and has to return a single one.  Valuations join
slotwise, and a slot's join is again an approximant of its `θ i` only by
that term's directedness — so the lemmas that do the merging live past
`IsDefEq.dir`, in `Sound.lean`, and only the two definitions they
merge are here. -/

def Valuation.join (ρ₁ ρ₂ : Valuation) : Valuation := fun i => (ρ₁ i).join (ρ₂ i)

/-- A valuation whose every slot approximates the corresponding `θ i`,
over the variables of `Γ` — the substitution's **source** — with the
approximants living in `Γ'`, its target.  The two contexts are separate
because that is the only way to say where the substitution ends: `θ` is
total, so it has junk past `Γ`, and `SubstEq Γ' θ θ Γ` types exactly
the slots named here. -/
def Valuation.Approx (Δ Γ' Γ : List VExpr) (θ σ : Subst) (ρ ρ' : Valuation) : Prop :=
  ∀ {{i A}}, Lookup Γ i A → Interp Δ Γ' (θ i) σ ρ (ρ' i)

theorem Valuation.Approx.nil {Δ Γ' Γ : List VExpr} {θ σ ρ} :
    Approx Δ Γ' Γ θ σ ρ Valuation.nil := fun {_ _} _ => .bot

/-- An approximant of a variable is below its slot. -/
theorem Interp.le_bvar {Δ Γ : List VExpr} {i σ ρ m}
    (H : Interp Δ Γ (.bvar i) σ ρ m) : m.LE Δ (ρ i) := by
  cases H with
  | bot => exact TShape.bot_le' rfl
  | bvar _ h => exact h

/-- Strengthening at one slot, which is all the merges need: the slot is
well-annotated, so `Interp.unweak` applies at `.skip .refl`. -/
theorem Interp.unweak_slot {Δ Γ' Γ'' : List VExpr} {s : VExpr} (hΔ : ⊢ Δ) (hΓ' : ⊢ Γ')
    (WΓ : Ctx.Lift' (.skip .refl) Γ' Γ'') {S : VExpr} (hs : Γ' ⊢ s : S)
    {σ e ρ x m} (hd : SubstEq Δ (σ.cons e) (σ.cons e) Γ'')
    (H : Interp Δ Γ'' s.lift (σ.cons e) (ρ.push x) m) :
    Interp Δ Γ' s σ ρ m :=
  (lift_eq_lift' (e := s) ▸ H).unweak hΔ hΓ' hs WΓ hd (fun _ => rfl)

/-- **Admissibility of a stage.**  The ambient context is well formed, the
stage is a typed substitution into it, the valuation is well formed, and
every variable's slot is an approximant of its type and a `Slot` at it —
hereditarily typed there, at a code that names the type, and named by the
variable it stands for.  intgrah's `SourceAdmissible`, plus the
naming his quotient makes unnecessary.  Without the hereditary typing
`Interp.lam`'s slot is unusable.

`⊢ Δ` and the stage's typing are fields because every consumer wants
them; `Adm.ctx` and `Adm.stage` read them back.  Slotwise well-formedness is *not* a field:
`Adm.wf` derives it from the slot's own hereditary typing. -/
def Adm (Δ Γ : List VExpr) (σ : Subst) (ρ : Valuation) : Prop :=
  (⊢ Δ) ∧ SubstEq Δ σ σ Γ ∧
    ∀ {i A}, Lookup Γ i A → ∃ a, Interp Δ Γ A σ ρ a ∧ TShape.Slot Δ (A.subst σ) a (σ i) (ρ i)

theorem Adm.ctx {Δ Γ : List VExpr} {σ ρ} (h : Adm Δ Γ σ ρ) : ⊢ Δ := h.1

theorem Adm.stage {Δ Γ : List VExpr} {σ ρ} (h : Adm Δ Γ σ ρ) :
    SubstEq Δ σ σ Γ := h.2.1

/-- The all-bottom valuation is admissible, for free.  This is the
hypothesis every inversion theorem is run under. -/
theorem Adm.bot {Δ Γ : List VExpr} {σ : Subst} (hΔ : ⊢ Δ)
    (W : SubstEq Δ σ σ Γ) : Adm Δ Γ σ .nil :=
  ⟨hΔ, W, fun {_ _} _ => ⟨.bot, .bot, .bot (.bot_bot rfl), .bot_mem⟩⟩

theorem Adm.lookupCanon {Δ Γ : List VExpr} {σ ρ} (h : Adm Δ Γ σ ρ) :
    ∀ {i A}, Lookup Γ i A →
      ∃ a, Interp Δ Γ A σ ρ a ∧ a.Slot Δ (A.subst σ) (σ i) (ρ i) := h.2.2

/-- Admissible valuations are well formed, slotwise.  Not a field: the
slot's own hereditary typing is well-formedness at the name, and
forgetting the name leaves exactly this. -/
theorem Adm.wf {Δ Γ : List VExpr} {σ ρ} (h : Adm Δ Γ σ ρ) : ρ.WF Δ Γ :=
  fun {_ _} hlk =>
    match h.lookupCanon hlk with
    | ⟨_, _, hn, _⟩ => hn.wf.forget

/-- Weakening the stage by one slot: `A` at `σ.tail` under `ρ` is
`A.lift` at `σ` under `ρ.push x`.  `Interp.weak'` at `Lift.refl.skip`. -/
theorem Interp.weak_one {Δ Γ Γ' : List VExpr} {A : VExpr} {σ ρ x m} (hΓ : ⊢ Γ)
    (WΓ : Ctx.Lift' Lift.refl.skip Γ Γ')
    (H : Interp Δ Γ A σ.tail ρ m) : Interp Δ Γ' A.lift σ (ρ.push x) m := by
  rw [lift_eq_lift']
  exact weak' (l := Lift.refl.skip) (σ' := σ) (ρ' := ρ.push x) hΓ H WΓ (fun _ => rfl)

/-- Extending an admissible valuation by a typed slot.  It asks for `⊢ Γ`, since the slots below are
re-read one binder up (`Interp.weak_one`).  It does *not* ask that the
type's approximants be types: `Adm` has no clause that would read it. -/
theorem Adm.cons {Δ Γ : List VExpr} {A : VExpr} {σ ρ x a} (h : Adm Δ Γ σ.tail ρ)
    (W : SubstEq Δ σ σ (A :: Γ))
    (hΓ : ⊢ Γ) (ha : Interp Δ Γ A σ.tail ρ a)
    (hslot : a.Slot Δ (A.subst σ.tail) (σ 0) x) :
    Adm Δ (A :: Γ) σ (ρ.push x) := by
  refine ⟨h.ctx, W, fun {i A'} hl => ?_⟩
  cases hl with
  | zero =>
    refine ⟨a, ha.weak_one hΓ (.skip .refl), hslot.1, ?_⟩
    have h2 := hslot.2; rwa [lift_subst]
  | succ hl =>
    obtain ⟨b, hb, hn, hbc⟩ := h.lookupCanon hl
    exact ⟨b, hb.weak_one hΓ (.skip .refl), hn, by rwa [lift_subst]⟩

/-! ## What the substitution lemma needs that the term does not say

`Interp.to_substTerm` takes an interpretation of `t[θ]` in `Γ'` apart and
rebuilds it for `t` in `Γ`.  Most of each clause's premises come back from
the subject's typing, inverted a layer at a time (`Basic.lean`); two do
not, and both are *semantic*:

* at a binder, rebuilding the extended stage's admissibility needs every
  approximant of the annotation to be a type (`IsTypeAt`);
* at an `app`, the clause's label link has to be recognised in the
  smaller context, and what does that is the function's own typing
  (`PinApp`).

These are `HasFixedness` in the original, where `HasSubstitution.app`
takes it as a hypothesis and `outputAtom_rawPi_fixed_support` turns it
into exactly this: a non-`⊥` response sits at a genuine point of the
domain.  They are stated here without `SoundTy`, so that `Interp.lean`
stays below it, and discharged in `Sound.lean` as a third conclusion of
`IsDefEq.sound`. -/

/-- **Every valuation approximating `θ` is below an admissible one that
still approximates it.**  `Adm` is not upward closed — enlarging a
valuation breaks its slots' typings — so this does not come for free, and
it is what lets the conditions below be stated where they are *provable*:
at the `Γ` side, each an immediate consequence of the subterm's own
`SoundTy`.

`Valuation.Approx.canon_one` (`Sound.lean`) is this at a single
substitution, which is the only kind that arises, and `Saturates.lift`
carries it under a binder. -/
def _root_.Lean4Lean.VExpr.Subst.Saturates (Δ Γ Γ' : List VExpr) (θ σ : Subst) (ρ : Valuation) : Prop :=
  ∀ {{ρ'}}, Valuation.Approx Δ Γ' Γ θ σ ρ ρ' →
    ∃ ρ'', Valuation.LE Δ Γ ρ' ρ'' ∧ Valuation.Approx Δ Γ' Γ θ σ ρ ρ'' ∧
      Adm Δ Γ (θ.comp σ) ρ''

/-- Every approximant of `t`, read as a code, names `t`: what saturation
at a sort says, and what an atom's top shape gives by downward closure. -/
def CodeAt (Γ : List VExpr) (t : VExpr) : Prop :=
  ∀ {{Δ : List VExpr}} {{σ ρ}}, Adm Δ Γ σ ρ →
    ∀ {m}, Interp Δ Γ t σ ρ m → TShape.WF Δ m (t.subst σ)

/-- Every approximant of `t` at an admissible stage is typed at an
approximant of `A`: `SoundTy Γ t A`'s `approx` half. -/
def TypedAt (Γ : List VExpr) (t A : VExpr) : Prop :=
  ∀ {{Δ : List VExpr}} {σ ρ}, Adm Δ Γ σ ρ →
    ∀ {m}, Interp Δ Γ t σ ρ m → ∃ a, Interp Δ Γ A σ ρ a ∧ TShape.HasType Δ m a

/-- **Every approximant of `A` is a type, and names `A` as a code.**  Both
halves exist already: it is `TypedAt` at `Sort 1` (any non-`Prop` sort
types the same shapes) together with `CodeAt`, which is how
`SoundTy Γ A (.sort u)` delivers it, with the typing at the sort `A` is derived at. -/
def IsTypeAt (Γ : List VExpr) (A : VExpr) : Prop :=
  TypedAt Γ A .type ∧ CodeAt Γ A ∧ ∃ u, Γ ⊢ A : .sort u ∧ TypedAt Γ A (.sort u)

/-- Typed at `Sort 1` is typed at `type` outright: the `⊥` witness the
existential allows is no weaker, since typing is monotone in the type and
`⊥` is below `type`.  This is `IsTypeAt`'s first half, read at a stage. -/
theorem TypedAt.apply {Γ Δ : List VExpr} {A : VExpr} {σ ρ} {c : TShape}
    (h : TypedAt Γ A .type) (hAdm : Adm Δ Γ σ ρ) (hc : Interp Δ Γ A σ ρ c) :
    c.HasType Δ .type := by
  obtain ⟨a, ha, hca⟩ := h hAdm hc
  exact hca.mono_r hAdm.ctx _ ha.le_sort (.sort rfl)

/-- A λ-shape approximating `F` has its label definitionally equal to the
argument's type at the stage.  In the original this is the function's
Π-fixedness and `outputAtom_rawPi_fixed_support`; here it is
`Interp.lam_label_ty` on `SoundTy F (Π A B)`. -/
def PinApp (Γ : List VExpr) (F a : VExpr) : Prop :=
  ∀ {{Δ : List VExpr}} {σ ρ} {n} {A : VExpr} {g : ShapeFun n}, Adm Δ Γ σ ρ →
    Interp Δ Γ F σ ρ (Shape.T (n := n+1) (ShapeS.lam A g)) → Stable Δ Γ σ a A

/-- The two gathered over the whole term, structurally — the semantic
counterpart of the shallow inversions in `Basic.lean`.

A subterm appears here only where `Interp` interprets it, since the only
consumer is `Interp.to_substTerm`, which recurses exactly where the
clauses do. A constant's clause reads a closed body at a stage of its own, so it asks
nothing. -/
def _root_.Lean4Lean.VExpr.Pinned (Γ : List VExpr) : VExpr → Prop
  | .app F a => PinApp Γ F a ∧ F.Pinned Γ ∧ a.Pinned Γ
  | .lam A b => IsTypeAt Γ A ∧ A.Pinned Γ ∧ b.Pinned (A :: Γ)
  | .forallE A B => IsTypeAt Γ A ∧ A.Pinned Γ ∧ B.Pinned (A :: Γ)
  | .proj _ _ e => e.Pinned Γ
  | _ => True

/-- Admissibility restricts along a context lift.  A variable of the
smaller context is one of the bigger (`Lookup.weak'`) and its type is the
same term lifted, so `Interp.unweak` moves that type's approximant down —
which is exactly the data `Adm` keeps. -/
theorem Adm.unlift {Δ Γ Γ' : List VExpr} {l σ ρ} (hΔ : ⊢ Δ) (hΓ : ⊢ Γ)
    (WΓ : Ctx.Lift' l Γ Γ') (W : SubstEq Δ σ σ Γ') (h : Adm Δ Γ' σ ρ) :
    Adm Δ Γ (σ.lift_l l) (fun i => ρ (l.liftVar i)) := by
  refine ⟨hΔ, W.lift_l WΓ hΓ, fun {i A} hlk => ?_⟩
  obtain ⟨a, ha, hn, hac⟩ := h.lookupCanon (hlk.weak' WΓ)
  obtain ⟨_, hlkty⟩ := Lookup.Ltype hΓ hlk
  exact ⟨a, ha.unweak hΔ hΓ hlkty WΓ W (fun _ => rfl), hn, by rwa [subst_lift'] at hac⟩

/-- A code's naming survives weakening, the same way a type's does. -/
theorem CodeAt.weak' {Γ Γ' : List VExpr} {l : Lift} {t T : VExpr} (hΓ : ⊢ Γ)
    (ht : Γ ⊢ t : T) (WΓ : Ctx.Lift' l Γ Γ') (h : CodeAt Γ t) :
    CodeAt Γ' (t.lift' l) := by
  intro Δ σ ρ hAdm c hc
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have := h (hAdm.unlift hΔ hΓ WΓ W) (hc.unweak hΔ hΓ ht WΓ W (fun _ => rfl))
  rwa [← subst_lift'] at this

theorem TypedAt.weak' {Γ Γ' : List VExpr} {l : Lift} {t A T : VExpr} (hΓ : ⊢ Γ)
    (ht : Γ ⊢ t : T) (WΓ : Ctx.Lift' l Γ Γ') (h : TypedAt Γ t A) :
    TypedAt Γ' (t.lift' l) (A.lift' l) := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  obtain ⟨a, ha, hty⟩ := h (hAdm.unlift hΔ hΓ WΓ W) (hm.unweak hΔ hΓ ht WΓ W (fun _ => rfl))
  exact ⟨a, ha.weak' hΓ WΓ (fun _ => rfl), hty⟩

theorem IsTypeAt.weak' {Γ Γ' : List VExpr} {l : Lift} {A T : VExpr} (hΓ : ⊢ Γ)
    (hA : Γ ⊢ A : T) (WΓ : Ctx.Lift' l Γ Γ') (h : IsTypeAt Γ A) :
    IsTypeAt Γ' (A.lift' l) :=
  let ⟨u, hu, ht⟩ := h.2.2
  ⟨h.1.weak' hΓ hA WΓ, h.2.1.weak' hΓ hA WΓ, u, hu.weak' henv WΓ, ht.weak' hΓ hA WΓ⟩

theorem PinApp.weak' {Γ Γ' : List VExpr} {l : Lift} {F a T : VExpr} (hΓ : ⊢ Γ)
    (hF : Γ ⊢ F : T) (WΓ : Ctx.Lift' l Γ Γ') (h : PinApp Γ F a) :
    PinApp Γ' (F.lift' l) (a.lift' l) := by
  intro Δ σ ρ n A g hAdm hf
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  exact Stable.weak' hΓ WΓ
    (h (hAdm.unlift hΔ hΓ WΓ W)
      (hf.unweak hΔ hΓ hF WΓ W (fun _ => rfl)))

theorem _root_.Lean4Lean.VExpr.Pinned.weak' {t : VExpr} {Γ Γ' : List VExpr} {l : Lift} {T : VExpr} (hΓ : ⊢ Γ)
    (ht : Γ ⊢ t : T) (W : Ctx.Lift' l Γ Γ') (h : t.Pinned Γ) : (t.lift' l).Pinned Γ' := by
  induction t generalizing Γ Γ' l T with
  | bvar | sort | const => trivial
  | proj _ _ _ ih =>
    obtain ⟨_, hAe⟩ := ht.proj_regular hΓ (.inl rfl)
    exact ih hΓ hAe W h
  | app _ _ ihF iha =>
    obtain ⟨hp, hF, ha⟩ := h
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := ht.app_regular hΓ (.inl rfl)
    exact ⟨hp.weak' hΓ hAF W, ihF hΓ hAF W hF, iha hΓ hAa W ha⟩
  | lam A b ihA ihb =>
    obtain ⟨hty, hPA, hPb⟩ := h
    obtain ⟨⟨u, hA⟩, _, hAb⟩ := ht.lam_regular hΓ (.inl rfl)
    have hAA := hA
    have hΓA : ⊢ (A :: Γ) := ⟨hΓ, u, hA⟩
    exact ⟨hty.weak' hΓ hAA W, ihA hΓ hAA W hPA, ihb hΓA hAb W.cons hPb⟩
  | forallE A B ihA ihB =>
    obtain ⟨hty, hPA, hPB⟩ := h
    obtain ⟨⟨u, hA⟩, _, hAB⟩ := ht.forallE_regular (.inl rfl)
    have hAA := hA
    have hΓA : ⊢ (A :: Γ) := ⟨hΓ, u, hA⟩
    exact ⟨hty.weak' hΓ hAA W, ihA hΓ hAA W hPA, ihB hΓA hAB W.cons hPB⟩

/-- The interpretation is closed under moving a shape up a level.  A shape
and its lift are equivalent in the order and `Interp` is downward closed,
so this is `Interp.mono` in one line — and it is what lets a proof
normalise every shape to a common level before applying a typing lemma,
whose transport only goes up. -/
theorem Interp.lift {Δ Γ : List VExpr} {t σ ρ} {m : TShape} (hΔ : ⊢ Δ) {k}
    (hk : m.1 ≤ k) (H : Interp Δ Γ t σ ρ m) : Interp Δ Γ t σ ρ (m.lift k) :=
  H.mono hΔ (.lift_le hΔ hk H.wf)
