import Lean4Lean.Theory.Typing.Labelled.Curried

/-! # What the model reads off the environment about a recursor

The recursor of the `j`th type of a block `d` takes the block's parameters, motives and minor
premises, the type's indices and the major premise (`recArgTys`), and concludes the motive at the
indices and the major premise (`recCod`). Its iota rule for a constructor `c`, the `q`th of the
block, is a closed equation over the recursor's binders followed by `c`'s fields (`iotaCtx`);
`iotaBody` is its right side under those binders. `RecSpec` collects what the model reads of
them; every field is a syntactic fact about a well-formed environment. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- The context of a telescope's `k`th entry: the entries before it, innermost first. -/
abbrev teleCtx (Ts : List VExpr) (k : Nat) : List VExpr := (Ts.take k).reverse

/-- A telescope's `k`th entry. -/
abbrev teleEntry (Ts : List VExpr) (k : Nat) : VExpr := Ts[k]?.getD default

section
variable (d : VInductDecl)

/-- The number of the recursor's binders before its indices: parameters, motives, minors. -/
def recNB : Nat := d.params.length + d.allTypes.length + d.allCtors.length

/-- The `j`th recursor's arguments at its own level parameters, outermost first. -/
def recArgTys0 (_j : Nat) (Tj : VInductiveType) : List VExpr :=
  let n := d.params.length
  let T := d.allTypes.length
  let C := d.allCtors.length
  let k := Tj.indices.length
  d.recBinders d.recLevels d.motiveLevel ++
    liftTele (T + C) (Tj.indices.map (·.instL d.recLevels)) ++
    [Tj.typeApp d.recLevels (bvars n (T + C + k)) (bvars k 0)]

/-- The recursor's arguments at levels `ls`. -/
def recArgTys (j : Nat) (Tj : VInductiveType) (ls : List VLevel) : List VExpr :=
  (recArgTys0 d j Tj).map (·.instL ls)

/-- The recursor's conclusion, under all its arguments: the motive at the indices and the major
premise. -/
def recCod (j : Nat) (Tj : VInductiveType) : VExpr :=
  let k := Tj.indices.length
  .app (.appN (.bvar (1 + k + d.allCtors.length + (d.allTypes.length - 1 - j))) (bvars k 1))
    (.bvar 0)

/-- The iota rule's binders for constructor `c`: the recursor's binders before the indices, then
`c`'s fields. -/
def iotaCtx (c : VConstructor) : List VExpr :=
  d.recBinders d.recLevels d.motiveLevel ++
    liftTele (d.allTypes.length + d.allCtors.length) (c.fields.map (·.type.instL d.recLevels))

/-- The iota rule's right side under its binders: the minor premise applied to the fields and to
the recursor at each recursive field. -/
def iotaBody (q : Nat) (c : VConstructor) : VExpr :=
  let ls := d.recLevels
  let recLs := VLevel.params d.recUVars
  let n := d.params.length
  let T := d.allTypes.length
  let C := d.allCtors.length
  let m := c.fields.length
  let ihs := c.recFields.map fun (k, ra) =>
    let l := ra.binders.length
    let xs := ra.binders.zipIdx.map fun (A, i) => (A.instL ls).reseat (T + C) k m 0 i
    let idx := ra.indices.map fun e => (e.instL ls).reseat (T + C) k m 0 l
    .lams xs <| .app
      (.appN (d.recConst recLs ra.typeIdx) (bvars n (T + C + m + l) ++
        bvars T (C + m + l) ++ bvars C (m + l) ++ idx))
      (.appN (.bvar (l + (m - 1 - k))) (bvars l 0))
  .appN (.bvar (m + (C - 1 - q))) (bvars m 0 ++ ihs)

/-- The recursor's arguments in the iota rule's left side under its binders: the binders, the
constructor's indices, and the constructor applied to the parameters and the fields. -/
def iotaArgs (c : VConstructor) : List VExpr :=
  let n := d.params.length
  let T := d.allTypes.length
  let C := d.allCtors.length
  let m := c.fields.length
  bvars n (T + C + m) ++ bvars T (C + m) ++ bvars C m ++
    c.indices.map (fun e => (e.instL d.recLevels).reseat (T + C) m m 0 0) ++
    [.appN (.const c.name d.recLevels) (bvars n (T + C + m) ++ bvars m 0)]

/-- The iota rule's type under its binders: the motive at the constructor's indices and at the
constructor applied to the parameters and the fields. -/
def iotaTy (j : Nat) (c : VConstructor) : VExpr :=
  let n := d.params.length
  let T := d.allTypes.length
  let C := d.allCtors.length
  let m := c.fields.length
  .app (.appN (.bvar (m + C + (T - 1 - j)))
      (c.indices.map fun e => (e.instL d.recLevels).reseat (T + C) m m 0 0))
    (.appN (.const c.name d.recLevels) (bvars n (T + C + m) ++ bvars m 0))

/-- The constructor's arguments in the iota rule's left side: the parameters and the fields. -/
def iotaCtorArgs (c : VConstructor) : List VExpr :=
  bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length) ++
    bvars c.fields.length 0

theorem iotaRule_rhs (q j : Nat) (c : VConstructor) :
    (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).rhs =
      .lams (iotaCtx d c) (iotaBody d q c) := rfl

end

/-- What the model reads off the environment about the `j`th recursor of a block `d` that
eliminates into every sort, at one of the block's own types: it is declared at its type, its telescope
and conclusion are well typed, its iota rules are rules of the environment whose right sides are
typed under their binders, their left sides' arguments are typed along the telescopes, it is not
also a constructor, and the block's constructors of the `j`th type are constructors the
model reads (`CtorSpec`), each at one position of the block. -/
structure RecSpec0 (rn : Name) (d : VInductDecl) (j : Nat) (Tj : VInductiveType) : Prop where
  ind : IndSpec Tj.name d j Tj
  nested : Tj.nested = none
  large : d.LargeElim
  name : d.recName j = rn
  notCtor : ∀ {d' t' T' c'}, ¬CtorSpec0 rn d' t' T' c'
  const : LModel.env.constants rn = some ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j Tj⟩
  tele : OnCtx (recArgTys0 d j Tj).reverse (LModel.env.IsType d.recUVars)
  cod : ∃ u, LModel.env.HasType d.recUVars (recArgTys0 d j Tj).reverse (recCod d j Tj) (.sort u)
  ctors : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    CtorSpec c.name d j Tj c
  nodup : ∀ {q q' : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    d.allCtors[q']? = some (j, c) → q = q'
  iota : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    LModel.env.defeqs (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c)
  ctx : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    OnCtx (iotaCtx d c).reverse (LModel.env.IsType d.recUVars)
  body : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    ∃ B, LModel.env.HasType d.recUVars (iotaCtx d c).reverse (iotaBody d q c) B
  /-- The iota rule's right side is typed under its binders at the rule's type. -/
  bodyTy : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    LModel.env.HasType d.recUVars (iotaCtx d c).reverse (iotaBody d q c) (iotaTy d j c)
  /-- Each field of the type's constructors lives in its declared sort. -/
  fieldTy : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    ∀ {k : Nat} {f : VField}, c.fields[k]? = some f →
      LModel.env.HasType d.uvars
        (teleCtx (d.params ++ c.fields.map (·.type)) (d.params.length + k)) f.type (.sort f.level)
  /-- The iota rule's left side applies the recursor to arguments typed along its telescope, and
  the constructor to arguments typed along its own, at every level. -/
  args : ∀ {q : Nat} {c : VConstructor} {ls : List VLevel}, d.allCtors[q]? = some (j, c) →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
    ArgsEq ((iotaCtx d c).map (·.instL ls)).reverse (recArgTys d j Tj ls)
      ((iotaArgs d c).map (·.instL ls)) ((iotaArgs d c).map (·.instL ls))
  ctorArgs : ∀ {q : Nat} {c : VConstructor} {ls : List VLevel}, d.allCtors[q]? = some (j, c) →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
    ArgsEq ((iotaCtx d c).map (·.instL ls)).reverse
      (ctorArgTys d c (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c) (iotaCtorArgs d c)

/-- `RecSpec0`, at the only block whose recursor has that name. -/
def RecSpec (rn : Name) (d : VInductDecl) (j : Nat) (Tj : VInductiveType) : Prop :=
  RecSpec0 rn d j Tj ∧ ∀ {d' j' Tj'}, RecSpec0 rn d' j' Tj' → d' = d ∧ j' = j ∧ Tj' = Tj

theorem RecSpec.unique {rn d j Tj d' j' Tj'} (h : RecSpec rn d j Tj) (h' : RecSpec rn d' j' Tj') :
    d = d' ∧ j = j' ∧ Tj = Tj' :=
  let ⟨e1, e2, e3⟩ := h.2 h'.1; ⟨e1.symm, e2.symm, e3.symm⟩

/-! ## The head an auxiliary type's constructors are applied at -/

/-- The levels the constructors of `Tj` are applied at, at the block's levels `L`: the
occurrence's, for an auxiliary type. -/
def headLvls (Tj : VInductiveType) (L : List VLevel) : List VLevel :=
  match Tj.nested with
  | none => L
  | some n => n.lvls.map (·.inst L)

/-- The parameters the constructors of `Tj` are applied at, at the block's levels `L` and
parameters `ps`: the occurrence's, for an auxiliary type. -/
def headPs (Tj : VInductiveType) (L : List VLevel) (ps : List VExpr) : List VExpr :=
  match Tj.nested with
  | none => ps
  | some n => n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps)

theorem headLvls_of_none {Tj : VInductiveType} (h : Tj.nested = none) (L : List VLevel) :
    headLvls Tj L = L := by simp [headLvls, h]

theorem headPs_of_none {Tj : VInductiveType} (h : Tj.nested = none) (L : List VLevel)
    (ps : List VExpr) : headPs Tj L ps = ps := by simp [headPs, h]

theorem headPs_subst (Tj : VInductiveType) (L : List VLevel) (ps : List VExpr) (τ : Subst) :
    (headPs Tj L ps).map (·.subst τ) = headPs Tj L (ps.map (·.subst τ)) := by
  unfold headPs; split
  · rfl
  · simp [VExpr.subst_subst, VExpr.Subst.consList_comp]

/-- The earlier constructor's arguments in an auxiliary recursor's iota rule, at levels `ls`: the
occurrence's parameters at the binders' parameters, then the fields. -/
def iotaHeadArgs (d : VInductDecl) (Tj : VInductiveType) (c : VConstructor) (ls : List VLevel) :
    List VExpr :=
  headPs Tj (d.recLevels.map (·.inst ls))
      (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length)) ++
    bvars c.fields.length 0

/-- The recursor's arguments in an auxiliary recursor's iota rule's left side, at levels `ls`:
the binders, the constructor's indices, and the earlier constructor at the head. -/
def iotaArgsA (d : VInductDecl) (Tj : VInductiveType) (c : VConstructor) (ls : List VLevel) :
    List VExpr :=
  bvars (recNB d) c.fields.length ++
    (c.indices.map fun e => (e.instL d.recLevels).reseat
      (d.allTypes.length + d.allCtors.length) c.fields.length c.fields.length 0 0).map
        (·.instL ls) ++
    [.appN (.const c.name (headLvls Tj (d.recLevels.map (·.inst ls)))) (iotaHeadArgs d Tj c ls)]

/-- The major premise in an auxiliary recursor's iota rule, at levels `ls`. -/
def iotaMajorA (d : VInductDecl) (Tj : VInductiveType) (c : VConstructor) (ls : List VLevel) :
    VExpr :=
  .appN (.const c.name (headLvls Tj (d.recLevels.map (·.inst ls)))) (iotaHeadArgs d Tj c ls)

/-- An auxiliary recursor's iota rule's type under its binders, at levels `ls`: the motive at the
constructor's indices and the major premise. -/
def iotaTyA (d : VInductDecl) (j : Nat) (Tj : VInductiveType) (c : VConstructor)
    (ls : List VLevel) : VExpr :=
  .app (.appN (.bvar (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j)))
      ((c.indices.map fun e => (e.instL d.recLevels).reseat
        (d.allTypes.length + d.allCtors.length) c.fields.length c.fields.length 0 0).map
          (·.instL ls)))
    (iotaMajorA d Tj c ls)

/-- What the model reads off the environment about the recursor of an auxiliary type `Tj` of a
block `d`, the `j`th of `d.allTypes`, that eliminates into every sort: as `RecSpec0`, except that
its constructors are read through the earlier type's (`lab`, `lab_relevel`): the major premise's
constructor shape is the earlier constructor's, at the levels and parameters the occurrence
gives (`headLvls`, `headPs`), and its labels are related along the auxiliary constructor's
telescope exactly when they are along the earlier one's. Every instance is informative. -/
structure RecSpecA0 (rn : Name) (d : VInductDecl) (j : Nat) (Tj : VInductiveType) : Prop where
  blk : ∃ s t, LModel.env.inducts s = some (d, t)
  ty : d.allTypes[j]? = some Tj
  aux : d.types.length ≤ j
  large : d.LargeElim
  name : d.recName j = rn
  notCtor : ∀ {d' t' T' c'}, ¬CtorSpec0 rn d' t' T' c'
  notOwn : ∀ {d' j' Tj'}, ¬RecSpec0 rn d' j' Tj'
  const : LModel.env.constants rn = some ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j Tj⟩
  tele : OnCtx (recArgTys0 d j Tj).reverse (LModel.env.IsType d.recUVars)
  cod : ∃ u, LModel.env.HasType d.recUVars (recArgTys0 d j Tj).reverse (recCod d j Tj) (.sort u)
  rel : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) →
    (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true
  nodup : ∀ {q q' : Nat} {c c' : VConstructor}, d.allCtors[q]? = some (j, c) →
    d.allCtors[q']? = some (j, c') → c.name = c'.name → q = q' ∧ c = c'
  iota : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    LModel.env.defeqs (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c)
  ctx : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    OnCtx (iotaCtx d c).reverse (LModel.env.IsType d.recUVars)
  body : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    ∃ B, LModel.env.HasType d.recUVars (iotaCtx d c).reverse (iotaBody d q c) B
  /-- Two constructor labels at the head, at related parameters, are related exactly when their
  field labels are related along the auxiliary constructor's own telescope. -/
  lab : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) →
    ∀ {Δ : List VExpr}, ⊢ Δ → ∀ {ps ps' fs fs' : List VExpr},
      ps.length = d.params.length → ps'.length = d.params.length →
      SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps')
        (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse →
      (CtorLabelEq Δ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
          (headPs Tj (d.recLevels.map (·.inst ls)) ps) fs c.name
          (headLvls Tj (d.recLevels.map (·.inst ls))) (headPs Tj (d.recLevels.map (·.inst ls)) ps')
          fs' ↔
        fs.length = c.fields.length ∧ fs'.length = c.fields.length ∧
          SubstEq Δ (Subst.dflt.consList (ps ++ fs)) (Subst.dflt.consList (ps' ++ fs'))
            (ctorTele d c (d.recLevels.map (·.inst ls))))
  /-- The iota rule's left side applies the recursor to arguments typed along its telescope. -/
  args : ∀ {q : Nat} {c : VConstructor} {ls : List VLevel}, d.allCtors[q]? = some (j, c) →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
    ArgsEq ((iotaCtx d c).map (·.instL ls)).reverse (recArgTys d j Tj ls)
      (iotaArgsA d Tj c ls) (iotaArgsA d Tj c ls)
  /-- Each constructor is the earlier constructor, at levels and arguments typed for it. -/
  head : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    ∃ dH tH TH cH, CtorSpec c.name dH tH TH cH ∧
      ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
        (∀ l ∈ headLvls Tj (d.recLevels.map (·.inst ls)), l.WF LModel.U) ∧
        (headLvls Tj (d.recLevels.map (·.inst ls))).length = dH.uvars ∧
        dH.level.inst (headLvls Tj (d.recLevels.map (·.inst ls))) ≈
          d.level.inst (d.recLevels.map (·.inst ls)) ∧
        (headPs Tj (d.recLevels.map (·.inst ls))
          (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length))).length =
          dH.params.length ∧
        ArgsEq ((iotaCtx d c).map (·.instL ls)).reverse
          (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))
          (iotaHeadArgs d Tj c ls) (iotaHeadArgs d Tj c ls) ∧
        (∃ n, Tj.nested = some n ∧ n.ind = TH.name ∧
          ∀ a ∈ n.args, a.ClosedN d.params.length) ∧
        ArgsEq (teleCtx (recArgTys d j Tj ls) (recNB d + Tj.indices.length))
          (indArgTys dH TH (headLvls Tj (d.recLevels.map (·.inst ls))))
          (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
              (d.allTypes.length + d.allCtors.length + Tj.indices.length)) ++
            bvars Tj.indices.length 0)
          (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
              (d.allTypes.length + d.allCtors.length + Tj.indices.length)) ++
            bvars Tj.indices.length 0) ∧
        ∀ a ∈ headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length 0),
          ∃ A, (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse ⊢ a : A
  /-- Each constructor's indices are the type's. -/
  indLen : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    c.indices.length = Tj.indices.length
  /-- The type's indices are a telescope over the parameters. -/
  idxTele : OnCtx (d.params ++ Tj.indices).reverse (LModel.env.IsType d.uvars)
  /-- The iota rule's right side is typed under its binders at the rule's type. -/
  bodyTy : ∀ {q : Nat} {c : VConstructor} {ls : List VLevel}, d.allCtors[q]? = some (j, c) →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
    ((iotaCtx d c).map (·.instL ls)).reverse ⊢ (iotaBody d q c).instL ls : iotaTyA d j Tj c ls
  /-- The head's labels at equivalent levels. -/
  lab_relevel : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
    ∀ {ls ls' : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → (∀ l ∈ ls', l.WF LModel.U) →
    List.Forall₂ (· ≈ ·) ls ls' →
    ∀ {Δ : List VExpr}, ⊢ Δ → ∀ {cn ls₀ ps₀ fs₀ ps fs},
      ps.length = d.params.length →
      SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps)
        (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse →
      CtorLabelEq Δ cn ls₀ ps₀ fs₀ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
        (headPs Tj (d.recLevels.map (·.inst ls)) ps) fs →
      CtorLabelEq Δ cn ls₀ ps₀ fs₀ c.name (headLvls Tj (d.recLevels.map (·.inst ls')))
        (headPs Tj (d.recLevels.map (·.inst ls')) ps) fs

/-- `RecSpecA0`, at the only block whose recursor has that name. -/
def RecSpecA (rn : Name) (d : VInductDecl) (j : Nat) (Tj : VInductiveType) : Prop :=
  RecSpecA0 rn d j Tj ∧ ∀ {d' j' Tj'}, RecSpecA0 rn d' j' Tj' → d' = d ∧ j' = j ∧ Tj' = Tj

/-- The recursors the model reads: of a block's own type, or of an auxiliary type. -/
def RecSpecG (rn : Name) (d : VInductDecl) (j : Nat) (Tj : VInductiveType) : Prop :=
  RecSpec rn d j Tj ∨ RecSpecA rn d j Tj

instance {rn d j Tj} : Coe (RecSpec rn d j Tj) (RecSpecG rn d j Tj) := ⟨Or.inl⟩

theorem RecSpecG.unique {rn d j Tj d' j' Tj'} (h : RecSpecG rn d j Tj)
    (h' : RecSpecG rn d' j' Tj') : d = d' ∧ j = j' ∧ Tj = Tj' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h.unique h'
  · exact absurd h.1 h'.1.notOwn
  · exact absurd h'.1 h.1.notOwn
  · let ⟨e1, e2, e3⟩ := h.2 h'.1; exact ⟨e1.symm, e2.symm, e3.symm⟩

namespace RecSpecG
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpecG rn d j Tj)
include hr

theorem ty : d.allTypes[j]? = some Tj :=
  hr.elim (fun h => VInductDecl.allTypes_getElem?_of_types h.1.ind.type) (·.1.ty)
theorem large : d.LargeElim := hr.elim (·.1.large) (·.1.large)
theorem name : d.recName j = rn := hr.elim (·.1.name) (·.1.name)
theorem notCtor {d' t' T' c'} : ¬CtorSpec0 rn d' t' T' c' := hr.elim (·.1.notCtor) (·.1.notCtor)
theorem const : LModel.env.constants rn = some ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j Tj⟩ :=
  hr.elim (·.1.const) (·.1.const)
theorem tele : OnCtx (recArgTys0 d j Tj).reverse (LModel.env.IsType d.recUVars) :=
  hr.elim (·.1.tele) (·.1.tele)
theorem cod : ∃ u, LModel.env.HasType d.recUVars (recArgTys0 d j Tj).reverse (recCod d j Tj) (.sort u) :=
  hr.elim (·.1.cod) (·.1.cod)
theorem ctx {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) :
    OnCtx (iotaCtx d c).reverse (LModel.env.IsType d.recUVars) :=
  hr.elim (·.1.ctx hq) (·.1.ctx hq)
theorem body {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) :
    ∃ B, LModel.env.HasType d.recUVars (iotaCtx d c).reverse (iotaBody d q c) B :=
  hr.elim (·.1.body hq) (·.1.body hq)

end RecSpecG

/-! ## A path's leaf -/

/-- The default entry. -/
def Entry.dflt : Entry TShape := ⟨default, TShape.bot, TShape.bot⟩

/-- The shape a full path through a recursor's shape ends in. -/
def leafOut (es : List (Entry TShape)) : TShape := (es.getLast?.getD Entry.dflt).out

/-- The shape a path through `m` ends in: its last entry's output, or `m` on the empty path. -/
def TShape.leafOf (m : TShape) (es : List (Entry TShape)) : TShape :=
  match es.getLast? with
  | none => m
  | some e => e.out

theorem TShape.leafOf_cons (m : TShape) (e : Entry TShape) (es : List (Entry TShape)) :
    m.leafOf (e :: es) = e.out.leafOf es := by
  cases es with
  | nil => rfl
  | cons e' es =>
    unfold leafOf; rw [List.getLast?_cons_cons]
    cases h : (e' :: es).getLast? with
    | none => simp at h
    | some x => rfl

theorem TShape.leafOf_ne_nil (m : TShape) {es : List (Entry TShape)} (h : es ≠ []) :
    m.leafOf es = leafOut es := by
  unfold leafOf leafOut
  cases he : es.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 he) h
  | some e => rfl

/-- The fields' approximants a constructor shape carries. -/
def fieldSlots : TShape → List TShape
  | ⟨_+1, .ctor _ _ _ _ fv⟩ => fv.map (·.T)
  | _ => []

/-- The first position of the variable `v` among a list of terms. -/
def idxOfBVar : List VExpr → Nat → Option Nat
  | [], _ => none
  | .bvar k :: es, v => if k = v then some 0 else (idxOfBVar es v).map (· + 1)
  | _ :: es, v => (idxOfBVar es v).map (· + 1)

theorem idxOfBVar_spec : ∀ {es : List VExpr} {v i : Nat}, idxOfBVar es v = some i →
    es[i]? = some (.bvar v)
  | [], _, _, h => nomatch h
  | .bvar k :: es, v, i, h => by
    simp only [idxOfBVar] at h
    split at h
    · cases h; subst_vars; rfl
    · obtain ⟨i', h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact (idxOfBVar_spec (es := es) h' :)
  | .sort _ :: es, _, _, h | .const _ _ :: es, _, _, h | .app _ _ :: es, _, _, h
  | .lam _ _ :: es, _, _, h | .forallE _ _ :: es, _, _, h | .proj _ _ _ :: es, _, _, h => by
    simp only [idxOfBVar] at h
    obtain ⟨i', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact (idxOfBVar_spec (es := es) h' :)

/-- The index position the `k`th field of `c` is read from, when it occurs among the indices of
`c`'s result. -/
abbrev fieldIdx (c : VConstructor) (k : Nat) : Option Nat :=
  idxOfBVar c.indices (c.fields.length - 1 - k)

/-- A field of the only constructor of a block at an instance that is a proposition is a proof
there, or occurs as an index of the constructor's result, its type being that index's at the
result's arguments before it. -/
def FieldKind (d : VInductDecl) (Tj : VInductiveType) (ls : List VLevel) (c : VConstructor)
    (k : Nat) (f : VField) : Prop :=
  f.level.inst (d.recLevels.map (·.inst ls)) ≈ VLevel.zero ∨
    ∃ (i : Nat) (u : VLevel), fieldIdx c k = some i ∧
      LModel.env.IsDefEq d.uvars (d.params ++ c.fields.map (·.type)).reverse
        (f.type.liftN (c.fields.length - k))
        ((teleEntry (d.params ++ Tj.indices) (d.params.length + i)).subst
          (Subst.dflt.consList ((VExpr.bvars d.params.length c.fields.length ++ c.indices).take
            (d.params.length + i))))
        (.sort u)

/-- Where the iota rule's right side reads the fields from: the major premise's constructor
shape (`none`) when the instance is informative, and otherwise the index inputs. -/
def fieldSrc (d : VInductDecl) (ls : List VLevel) (c : VConstructor) : Option (List (Option Nat)) :=
  if (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel then none
  else some ((List.range c.fields.length).map (fieldIdx c))

/-- The recursor's reduction at an instance that is a proposition, of a block with one
constructor whose fields are proofs or indices there: every constructor shape is `⊥`, so the
reduction reads no constructor; it fires at field labels typed along the constructor's telescope at
the path's parameters where the path's index labels are the constructor's indices at those
parameters and fields. -/
def RecWitnessP (Δ : List VExpr) (d : VInductDecl) (j : Nat) (Tj : VInductiveType)
    (ls : List VLevel) (c : VConstructor) (ts fs : List VExpr) : Prop :=
  (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = false ∧
    d.allCtors = [(j, c)] ∧
    (∀ (k : Nat) (f : VField), c.fields[k]? = some f → FieldKind d Tj ls c k f) ∧
    fs.length = c.fields.length ∧
    SubstEq Δ (Subst.dflt.consList (ts.take d.params.length ++ fs))
      (Subst.dflt.consList (ts.take d.params.length ++ fs)) (ctorTele d c (d.recLevels.map (·.inst ls))) ∧
    ∀ i a b, c.indices[i]? = some a → ts[recNB d + i]? = some b →
      Δ ⊢ (a.instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (ts.take d.params.length ++ fs)) ≡ b :
        (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
          (Subst.dflt.consList (ts.take (recNB d + i)))

/-- The type former a constructor of `Tj` builds: `Tj`'s, or the occurrence's for an auxiliary
type. -/
def headName (Tj : VInductiveType) : Name :=
  match Tj.nested with
  | none => Tj.name
  | some n => n.ind

/-- Every projection of the type the constructor `c` builds is allowed at the levels the
constructors of `Tj` are applied at. -/
def HeadProjAllowed (d : VInductDecl) (Tj : VInductiveType) (ls : List VLevel)
    (c : VConstructor) : Prop :=
  ∀ {dH tH TH cH}, CtorSpec c.name dH tH TH cH → ∀ k < cH.fields.length,
    dH.ProjAllowed cH (headLvls Tj (d.recLevels.map (·.inst ls))) k

/-- The recursor's reduction at an informative instance of a structure with η: whatever the
major premise's input, the field labels are its label's projections, up to definitional
equality, and the fields' inputs are the input's fields if it is a constructor shape. -/
def RecWitnessE (Δ : List VExpr) (d : VInductDecl) (Tj : VInductiveType) (ls : List VLevel)
    (c : VConstructor) (ts fs : List VExpr) : Prop :=
  (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧ IsEtaCtor c.name ∧
    HeadProjAllowed d Tj ls c ∧ ∃ e, ts.getLast? = some e ∧
      CtorLabelEq Δ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
        (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length))
        (VExpr.projs (headName Tj) c.fields.length e) c.name
        (headLvls Tj (d.recLevels.map (·.inst ls)))
        (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length)) fs

/-- **The recursor's reduction at a full list of arguments `ts` and inputs `xs`**: at an
informative instance of a constructor without η, the major premise's input is a constructor shape
for `c`, the `q`th constructor of the block, whose parameter and field labels are the parameters
among `ts` and `fs`, up to definitional equality; with η, `RecWitnessE`; at a proposition,
`RecWitnessP`. The recursor's levels are `ls`; the constructor's are the block's at them. -/
def RecWitness (Δ : List VExpr) (d : VInductDecl) (j : Nat) (Tj : VInductiveType)
    (ls : List VLevel) (ts : List VExpr) (xs : List TShape) (q : Nat) (c : VConstructor)
    (fs : List VExpr) : Prop :=
  d.allCtors[q]? = some (j, c) ∧
  (((Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧ ¬IsEtaCtor c.name ∧
    ∃ k lsc psc fl fv,
    xs.getLast?.getD TShape.bot = Shape.T (n := k+1) (.ctor c.name lsc psc fl fv) ∧
    CtorLabelEq Δ c.name lsc psc fl c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length)) fs) ∨
  RecWitnessP Δ d j Tj ls c ts fs ∨ RecWitnessE Δ d Tj ls c ts fs)

/-- The stage the iota rule's right side is read at: the recursor's binders' labels, then the
fields'. -/
abbrev iotaStage (d : VInductDecl) (ts fs : List VExpr) : Subst :=
  Subst.dflt.consList (ts.take (recNB d) ++ fs)

end Lean4Lean.Labelled
