import Lean4Lean.Theory.Typing.Labelled.RecJoin

/-! # The recursor of a structure with η

At an informative instance of a structure with η, the recursor's reduction reads its field labels
off the major premise's projections (`RecWitnessE`). Projections of related major premises are
related (`RecSpecG.etaProj_congr`), which is what the recursor's meta-theory asks of them; a
structure has one constructor, so the reduction names it (`RecSpecG.eta_unique`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## Levels read at a number of level parameters -/

/-- The levels `ls` read at `n` level parameters. -/
abbrev padL (n : Nat) (ls : List VLevel) : List VLevel := (VLevel.params n).map (VLevel.inst ls)

theorem padL_wf {n : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) :
    ∀ l ∈ padL n ls, l.WF LModel.U := by
  intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls

theorem padL_length {n : Nat} {ls : List VLevel} : (padL n ls).length = n := by simp

theorem inst_padL {n : Nat} {ls : List VLevel} {l : VLevel} (h : l.WF n) :
    l.inst (padL n ls) = l.inst ls := by
  rw [← VLevel.inst_inst, VLevel.inst_id h]

theorem instL_padL {n : Nat} {ls : List VLevel} {e : VExpr} (h : e.LevelWF n) :
    e.instL (padL n ls) = e.instL ls := by
  rw [← instL_instL, h.instL_id]

theorem onCtx_levelWF {E : VEnv} {U : Nat} : ∀ {Γ : List VExpr}, OnCtx Γ (E.IsType U) →
    OnCtx Γ fun _ A => A.LevelWF U
  | [], _ => trivial
  | _ :: _, ⟨h1, _, h2⟩ => ⟨onCtx_levelWF h1, (h2.levelWF (onCtx_levelWF h1)).1⟩

theorem onCtx_mem {P : VExpr → Prop} : ∀ {Γ : List VExpr}, OnCtx Γ (fun _ A => P A) →
    ∀ A ∈ Γ, P A
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h1, h2⟩, A, hA => by
    rcases List.mem_cons.1 hA with rfl | hA
    · exact h2
    · exact onCtx_mem h1 A hA

theorem recLevels_padL {d : VInductDecl} {ls : List VLevel} :
    d.recLevels.map (·.inst (padL d.recUVars ls)) = d.recLevels.map (·.inst ls) :=
  List.map_congr_left fun _ hl => inst_padL (VInductDecl.recLevels_WF _ hl)

theorem RecSpecG.recArgTys_padL {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel} :
    recArgTys d j Tj (padL d.recUVars ls) = recArgTys d j Tj ls := by
  have h := onCtx_mem (onCtx_levelWF hr.tele)
  exact List.map_congr_left fun e he => instL_padL (h e (List.mem_reverse.2 he))

/-! ## Projections of related terms of a structure -/

theorem ctorTele_fields_eq {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    ctorTele d c ls = ((c.fields.take c.fields.length).map (·.type.instL ls)).reverse ++
      (d.params.map (·.instL ls)).reverse := by
  rw [ctorTele_eq, List.take_of_length_le (Nat.le_refl _)]
  simp [List.map_reverse, List.reverse_append, List.map_map, Function.comp_def]


section
variable {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {c : VConstructor}
  (hT : IndSpec s d t T) (h1 : T.ctors = [c])
  {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
include hT h1 hls

/-- **Projections of related terms of a structure at related parameters are related along the
field telescope**, when every projection is allowed. -/
theorem IndSpec.projs_congr (hlen : ls.length = d.uvars) (hI : T.indices = []) {Γ : List VExpr}
    (hΓ : ⊢ Γ) {x x' : VExpr} {u : VLevel} {As As' : List VExpr}
    (hA : As.length = d.params.length) (hA' : As'.length = d.params.length)
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As')
      (d.params.map (·.instL ls)).reverse)
    (hS : Γ ⊢ .appN (.const s ls) As ≡ .appN (.const s ls) As' : .sort u)
    (hx : Γ ⊢ x ≡ x' : .appN (.const s ls) As)
    (hP : ∀ k < c.fields.length, d.ProjAllowed c ls k) :
    ∀ k, k ≤ c.fields.length →
      SubstEq Γ (Subst.dflt.consList (As ++ VExpr.projs s k x))
        (Subst.dflt.consList (As' ++ VExpr.projs s k x'))
        (((c.fields.take k).map (·.type.instL ls)).reverse ++ (d.params.map (·.instL ls)).reverse)
  | 0, _ => by simpa [VExpr.projs] using W
  | k+1, hk => by
    have Wk := IndSpec.projs_congr hlen hI hΓ hA hA' W hS hx hP k (by omega)
    have hkf : k < c.fields.length := by omega
    have hfk : c.fields[k]? = some c.fields[k] := List.getElem?_eq_getElem hkf
    have hE := hT.field_entry h1 hls hfk
    have HT := hE.substDF henv (hT.field_ctx h1 hls k) hΓ Wk
    have hPT : Γ ⊢ c.projType ls s k As x ≡ c.projType ls s k As' x' :
        .sort (c.fields[k].level.inst ls) := by
      simpa [VConstructor.projType, List.getOpt_eq_getElem?, hfk] using HT
    have hS' : Γ ⊢ .appN (.const s ls) (As ++ []) ≡ .appN (.const s ls) (As' ++ []) : .sort u := by
      simpa using hS
    have H := VEnv.IsDefEq.projDF hT.inducts (by rw [List.getOpt_eq_getElem?]; exact hT.type) h1
      (by rw [List.getOpt_eq_getElem?]; exact hfk) hls hlen hA (by simp [hI]) hA'
      (by simp [hI]) hS' (by simpa using hx) (hP k hkf) hPT
    rw [projs_concat, projs_concat, ← List.append_assoc, ← List.append_assoc,
      Subst.consList_concat, Subst.consList_concat, List.take_add_one, hfk]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons_append]
    refine .cons (u := c.fields[k].level.inst ls) Wk
      (by simpa [List.map_map, Function.comp_def] using hE) ?_
    simpa [VConstructor.projType, List.getOpt_eq_getElem?, hfk] using H

/-- **A constructor application's projections are its fields**, as labels of the constructor at
its parameters, when every projection is allowed. -/
theorem IndSpec.projs_mk (hlen : ls.length = d.uvars) (hI : T.indices = []) {cn t'}
    (hc : CtorSpec cn d t' T c) {Γ : List VExpr} (hΓ : ⊢ Γ) {As fs : List VExpr}
    (hA : As.length = d.params.length) (hfl : fs.length = c.fields.length)
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As)
      (d.params.map (·.instL ls)).reverse)
    (Wf : SubstEq Γ (Subst.dflt.consList (As ++ fs)) (Subst.dflt.consList (As ++ fs))
      (ctorTele d c ls))
    (hX : Γ ⊢ .appN (.const cn ls) (As ++ fs) : .appN (.const s ls) As)
    (hP : ∀ k < c.fields.length, d.ProjAllowed c ls k) :
    CtorLabelEq Γ cn ls As (VExpr.projs s c.fields.length (.appN (.const cn ls) (As ++ fs)))
      cn ls As fs := by
  have H := hT.projIota h1 hls hlen hc hΓ hA (Is := []) (by simp [hI]) hfl W Wf (by simpa using hX)
  have W' := hT.projs_fields h1 hls hΓ W (X := .appN (.const cn ls) (As ++ fs)) (fl := fs)
    c.fields.length (Nat.le_refl _) fun j hj =>
      ⟨fs[j]'(by omega), List.getElem?_eq_getElem _,
        H j c.fields[j] _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem _)
          fun i hi => hP i (by omega)⟩
  rw [List.take_of_length_le (by omega)] at W'
  refine ⟨rfl, forall₂_equiv_refl _, d, t', T, c, hc, hls, hls, hlen, hA, hA, by simp, hfl, ?_⟩
  rw [ctorTele_fields_eq]; exact W'

end

/-! ## The structure a recursor's reduction with η names -/

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpecG rn d j Tj)
include hr

/-- **A structure has one constructor**: at a constructor with η, the recursor's reduction names
it. -/
theorem RecSpecG.eta_unique {q q' : Nat} {c c' : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hq' : d.allCtors[q']? = some (j, c'))
    (heta : IsEtaCtor c.name) : q = q' ∧ c = c' := by
  obtain ⟨d₀, t₀, T₀, c₀, hc₀, hl₀, -, -⟩ := heta
  have hone : ∀ {a b : VConstructor}, a ∈ T₀.ctors → b ∈ T₀.ctors → a = b := by
    intro a b ha hb
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl₀
    rw [hx, List.mem_singleton] at ha hb; rw [ha, hb]
  rcases hr with hr | hr
  · have hc := hr.1.ctors hq
    have hc' := hr.1.ctors hq'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₀
    obtain rfl := hone hc.1.mem hc'.1.mem
    exact ⟨hr.1.nodup hq hq', rfl⟩
  · obtain ⟨dH, tH, TH, cH, hcH, hH⟩ := hr.1.head hq
    obtain ⟨dH', tH', TH', cH', hcH', hH'⟩ := hr.1.head hq'
    have hpl : ∀ l ∈ List.replicate d.recUVars VLevel.zero, l.WF LModel.U := by
      intro l hl; rw [List.eq_of_mem_replicate hl]; trivial
    obtain ⟨-, -, -, -, -, ⟨n, hn, hnm, -⟩, -⟩ := hH hpl List.length_replicate
    obtain ⟨-, -, -, -, -, ⟨n', hn', hnm', -⟩, -⟩ := hH' hpl List.length_replicate
    cases hn.symm.trans hn'
    obtain ⟨rfl, rfl, rfl⟩ := hcH.1.ind.unique (hnm'.symm.trans hnm ▸ hcH'.1.ind)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcH.unique hc₀
    have e := hone hcH.1.mem hcH'.1.mem
    subst e
    exact hr.1.nodup hq hq' (hcH.1.name.symm.trans hcH'.1.name)

end

/-- Substitutions compose along a diagonal one, at the model's environment. -/
theorem SubstEq.compDF {Δ P : List VExpr} (hΔ : ⊢ Δ) {σ σ' : VExpr.Subst}
    (W : SubstEq Δ σ σ' P) {θ θ' Q} (H : SubstEq P θ θ' Q) :
    SubstEq Δ (θ.comp σ) (θ'.comp σ') Q := by
  induction H with
  | nil => exact .nil
  | cons _ hA hh ih =>
    refine .cons ih hA ?_
    have := hh.substDF henv W.wf hΔ W
    rw [subst_subst] at this
    exact this

/-! ## The major premise's type -/

theorem typeApp_head (Tj : VInductiveType) (L : List VLevel) (ps idx : List VExpr) :
    Tj.typeApp L ps idx =
      .appN (.const (headName Tj) (headLvls Tj L)) (headPs Tj L ps ++ idx) := by
  cases h : Tj.nested <;> simp [VInductiveType.typeApp, headName, headLvls, headPs, h]

theorem bvars_subst_take {n k : Nat} {pre : List VExpr} (h : pre.length = n + k) :
    (bvars n k).map (·.subst (Subst.dflt.consList pre)) = pre.take n := by
  obtain ⟨A, B, rfl, hA, hB⟩ : ∃ A B, pre = A ++ B ∧ A.length = n ∧ B.length = k :=
    ⟨pre.take n, pre.drop n, (List.take_append_drop ..).symm, by simp; omega, by simp; omega⟩
  subst hA hB
  have e := subst_bvars_consList_ge (Subst.dflt.consList A) B A.length 0
  rw [Nat.zero_add] at e
  rw [Subst.consList_append, e, subst_bvars_consList, List.take_left]

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpecG rn d j Tj)
  {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
include hr hls

theorem RecSpecG.recArgTys_noIdx (hI : Tj.indices = []) :
    recArgTys d j Tj ls = (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) ++
      [(VExpr.appN (.const (headName Tj) (headLvls Tj d.recLevels))
        (headPs Tj d.recLevels
          (bvars d.params.length (d.allTypes.length + d.allCtors.length)))).instL ls] := by
  rw [recArgTys_eq, typeApp_head, hI]
  simp [liftTele]

/-- **The major premises of related arguments are related at the head's type former**, at related
parameters, for a type without indices. -/
theorem RecSpecG.major_defeq (hI : Tj.indices = []) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts ts' : List VExpr} (hargs : ArgsEq Θ (recArgTys d j Tj ls) ts ts') :
    ∃ e e', ts.getLast? = some e ∧ ts'.getLast? = some e' ∧ ∃ u,
      Θ ⊢ .appN (.const (headName Tj) (headLvls Tj (d.recLevels.map (·.inst ls))))
          (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length)) ≡
        .appN (.const (headName Tj) (headLvls Tj (d.recLevels.map (·.inst ls))))
          (headPs Tj (d.recLevels.map (·.inst ls)) (ts'.take d.params.length)) : .sort u ∧
      Θ ⊢ e ≡ e' : .appN (.const (headName Tj) (headLvls Tj (d.recLevels.map (·.inst ls))))
          (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length)) := by
  have hT := hr.tele' hls
  have hQ := hr.recArgTys_noIdx hls hI
  rw [hQ] at hT hargs
  obtain ⟨h1, h2, W⟩ := hargs
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  rcases eq_nil_or_snoc ts with rfl | ⟨pre, e, rfl⟩
  · rw [List.length_nil, List.length_append, List.length_singleton] at h1
    exact absurd h1.symm (Nat.succ_ne_zero _)
  rcases eq_nil_or_snoc ts' with rfl | ⟨pre', e', rfl⟩
  · rw [List.length_nil, List.length_append, List.length_singleton] at h2
    exact absurd h2.symm (Nat.succ_ne_zero _)
  simp only [List.length_append, List.length_map, hB, List.length_singleton] at h1 h2
  rw [Subst.consList_concat, Subst.consList_concat, List.reverse_append, List.reverse_singleton,
    List.singleton_append] at W
  obtain _ | ⟨W', hM, hh⟩ := W
  replace W' : SubstEq Θ (Subst.dflt.consList pre) (Subst.dflt.consList pre') _ := W'
  replace hh : Θ ⊢ e ≡ e' : VExpr.subst _ (Subst.dflt.consList pre) := hh
  have hctx : ⊢ ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).reverse := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hT; exact hT.1
  have hS := hM.substDF henv hctx hΘ W'
  have hlen : pre.length = d.params.length + (d.allTypes.length + d.allCtors.length) := by
    simp only [recNB] at h1; omega
  have hlen' : pre'.length = d.params.length + (d.allTypes.length + d.allCtors.length) := by
    simp only [recNB] at h2; omega
  have hred {p : List VExpr} (hp : p.length = d.params.length +
      (d.allTypes.length + d.allCtors.length)) :
      ((VExpr.appN (.const (headName Tj) (headLvls Tj d.recLevels))
        (headPs Tj d.recLevels
          (bvars d.params.length (d.allTypes.length + d.allCtors.length)))).instL ls).subst
        (Subst.dflt.consList p) =
      .appN (.const (headName Tj) (headLvls Tj (d.recLevels.map (·.inst ls))))
        (headPs Tj (d.recLevels.map (·.inst ls)) (p.take d.params.length)) := by
    have e0 : ∀ L ps, VExpr.appN (.const (headName Tj) (headLvls Tj L)) (headPs Tj L ps) =
        Tj.typeApp L ps [] := fun L ps => by rw [typeApp_head, List.append_nil]
    rw [e0, e0, VInductiveType.typeApp_instL, VInductiveType.typeApp_subst]
    simp only [List.map_nil, instL_bvars]
    rw [bvars_subst_take hp]
  have htake {p : List VExpr} {a : VExpr} (hp : p.length = d.params.length +
      (d.allTypes.length + d.allCtors.length)) :
      (p ++ [a]).take d.params.length = p.take d.params.length :=
    List.take_append_of_le_length (by omega)
  rw [hred hlen, hred hlen'] at hS
  rw [hred hlen] at hh
  rw [htake hlen, htake hlen']
  exact ⟨e, e', by rw [List.getLast?_append, List.getLast?_singleton]; rfl,
    by rw [List.getLast?_append, List.getLast?_singleton]; rfl, _, hS, hh⟩

end

theorem headPs_length_some {Tj : VInductiveType} {n : VNested} (hn : Tj.nested = some n)
    (L : List VLevel) (ps : List VExpr) : (headPs Tj L ps).length = n.args.length := by
  simp [headPs, hn]

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpecG rn d j Tj)
  {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
include hr hls

/-- **The structure a constructor with η builds**, and its parameters at related arguments of the
recursor, at the levels and parameters the type's constructors are applied at. -/
theorem RecSpecG.eta_head {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c))
    (heta : IsEtaCtor c.name) :
    ∃ dH tH TH cH, CtorSpec c.name dH tH TH cH ∧ TH.ctors = [cH] ∧ TH.indices = [] ∧
      IndSpec (headName Tj) dH tH TH ∧ Tj.indices = [] ∧ cH.fields.length = c.fields.length ∧
      (∀ l ∈ headLvls Tj (d.recLevels.map (·.inst ls)), l.WF LModel.U) ∧
      (headLvls Tj (d.recLevels.map (·.inst ls))).length = dH.uvars ∧
      ∀ {Θ ts ts' : List VExpr}, ⊢ Θ → ArgsEq Θ (recArgTys d j Tj ls) ts ts' →
        (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length)).length =
          dH.params.length ∧
        (headPs Tj (d.recLevels.map (·.inst ls)) (ts'.take d.params.length)).length =
          dH.params.length ∧
        SubstEq Θ (Subst.dflt.consList
            (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length)))
          (Subst.dflt.consList
            (headPs Tj (d.recLevels.map (·.inst ls)) (ts'.take d.params.length)))
          (dH.params.map (·.instL (headLvls Tj (d.recLevels.map (·.inst ls))))).reverse := by
  obtain ⟨d₀, t₀, T₀, c₀, hc₀, hl₀, hI₀, -⟩ := heta
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl₀
  have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hNn : d.params.length ≤ recNB d := by simp [recNB]; omega
  rcases hr with hr | hr
  · have hc := hr.1.ctors hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₀
    have hcx : c = x := by have := hc.1.mem; rw [hx, List.mem_singleton] at this; exact this
    subst hcx
    have hnest := hr.1.nested
    refine ⟨d, j, Tj, c, hc, hx, hI₀, by simpa [headName, hnest] using hr.1.ind, hI₀, rfl,
      ?_, ?_, fun {Θ ts ts'} hΘ hargs => ?_⟩
    · rw [headLvls_of_none hnest]
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
    · simp [headLvls_of_none hnest, VInductDecl.recLevels_length]
    · simp only [headPs_of_none hnest, headLvls_of_none hnest, List.length_take]
      exact ⟨by rw [hargs.1]; omega, by rw [hargs.2.1]; omega, params_substEq hargs⟩
  · obtain ⟨dH, tH, TH, cH, hcH, hH⟩ := hr.1.head hq
    obtain ⟨hHw, hHl, -, hPl, hcargs, ⟨n, hn, hnm, -⟩, hidx, -⟩ :=
      hH (padL_wf hls) padL_length
    rw [recLevels_padL] at hHw hHl hPl hcargs hidx
    rw [RecSpecG.recArgTys_padL (.inr hr)] at hidx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcH.unique hc₀
    have hcx : cH = x := by have := hcH.1.mem; rw [hx, List.mem_singleton] at this; exact this
    subst hcx
    have hname : headName Tj = TH.name := by simp [headName, hn, hnm]
    have hPl' := hPl
    rw [headPs_length_some hn] at hPl'
    have hTjI : Tj.indices = [] := by
      have h1 := hidx.1
      simp only [List.length_append, headPs_length_some hn, length_bvars, indArgTys,
        List.length_map, hI₀, List.append_nil, hPl'] at h1
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hfl : cH.fields.length = c.fields.length := by
      have h1 := hcargs.1
      simp only [iotaHeadArgs, List.length_append, headPs_length_some hn, length_bvars, ctorArgTys,
        List.length_map, hPl'] at h1
      omega
    refine ⟨dH, tH, TH, cH, hcH, hx, hI₀, hname ▸ hcH.1.ind, hTjI, hfl, hHw, hHl,
      fun {Θ ts ts'} hΘ hargs => ?_⟩
    refine ⟨by rw [headPs_length_some hn, hPl'], by rw [headPs_length_some hn, hPl'], ?_⟩
    have hpre := (show ArgsEq Θ ((recArgTys d j Tj ls).take (recNB d) ++
        (recArgTys d j Tj ls).drop (recNB d)) ts ts' by
      rw [List.take_append_drop]; exact hargs).takeLen
    rw [List.length_take, Nat.min_eq_left (by omega)] at hpre
    rw [hTjI] at hidx
    simp only [List.length_nil, Nat.add_zero] at hidx
    have W := SubstEq.compDF hΘ hpre.2.2 hidx.2.2
    simp only [VExpr.Subst.consList_comp, VExpr.Subst.dflt_comp, indArgTys, hI₀,
      List.append_nil] at W
    have hb : ∀ k, bvars 0 k = [] := fun _ => by simp [bvars]
    simp only [hb, List.append_nil, List.map_append, List.map_nil] at W
    have htk {p : List VExpr} (hp : p.length = (recArgTys d j Tj ls).length) :
        (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
          (d.allTypes.length + d.allCtors.length))).map
          (·.subst (Subst.dflt.consList (p.take (recNB d)))) =
        headPs Tj (d.recLevels.map (·.inst ls)) (p.take d.params.length) := by
      rw [headPs_subst, bvars_subst_take (by simp [recNB] at hpl ⊢; omega), List.take_take,
        Nat.min_eq_left hNn]
    rw [htk hargs.1, htk hargs.2.1] at W
    exact W

/-- **Projections of the major premises of related arguments are related**, at a constructor with
η whose projections are allowed: as labels of the head's constructor at the related parameters. -/
theorem RecSpecG.etaProj_congr {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c))
    (heta : IsEtaCtor c.name) (hPA : HeadProjAllowed d Tj ls c) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts ts' : List VExpr} (hargs : ArgsEq Θ (recArgTys d j Tj ls) ts ts') {e e' : VExpr}
    (he : ts.getLast? = some e) (he' : ts'.getLast? = some e') :
    CtorLabelEq Θ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) (ts.take d.params.length))
      (VExpr.projs (headName Tj) c.fields.length e) c.name
      (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) (ts'.take d.params.length))
      (VExpr.projs (headName Tj) c.fields.length e') := by
  obtain ⟨dH, tH, TH, cH, hcH, h1, hTI, hIS, hTjI, hfl, hHw, hHl, hP⟩ := hr.eta_head hls hq heta
  obtain ⟨hPl, hPl', W⟩ := hP hΘ hargs
  obtain ⟨e₀, e₀', he₀, he₀', u, hS, hx⟩ := hr.major_defeq hls hTjI hΘ hargs
  cases he.symm.trans he₀; cases he'.symm.trans he₀'
  have Wf := hIS.projs_congr h1 hHw hHl hTI hΘ hPl hPl' W hS hx (hPA hcH)
    cH.fields.length (Nat.le_refl _)
  refine ⟨rfl, forall₂_equiv_refl _, dH, tH, TH, cH, hcH, hHw, hHw, hHl, hPl, hPl',
    by simp [hfl], by simp [hfl], ?_⟩
  rw [← hfl, ctorTele_fields_eq]; exact Wf

end

end Lean4Lean.Labelled
