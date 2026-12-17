import Lean4Lean.Theory.Typing.Labelled.EnvInd

/-!
# Recursor specs from a well-formed block

`VInductDecl.GeneratedWF` types each recursor in `envC` and each iota rule in `envR`, the
environment extended by the block's types, constructors and recursors. Every field of `RecSpec0`
reads off those typings (`RecSpec0.of_block`): the telescope and conclusion from the recursor's
type, the binders and the right side from the rule, and the left side's arguments by inverting
the recursor's and the constructor's applications, which takes unique typing and Π-injectivity in
`envT` and `envR` (`VEnv.TypingInv`). Constructor specs and `notCtor` are hypotheses: they are
facts about the whole environment.
-/

namespace Lean4Lean
open VExpr

namespace VEnv
variable {env : VEnv} {U : Nat}

/-- A constructor's declared type is its telescope of parameters and fields, in `envT`. -/
theorem ctor_defeq_of_block {env₀ envT : VEnv} {d : VInductDecl} {T : VInductiveType}
    {c : VConstructor} (hd : d.WF env₀) (hT : env₀.addConstList d.typeConsts = some envT)
    (henvT : envT.Ordered) (hI : envT.TypingInv d.uvars) (hTmem : T ∈ d.types)
    (hc : c ∈ T.ctors) :
    envT.IsTele d.uvars [] (d.params ++ c.fields.map (·.type)) ∧ ∃ u,
    envT.IsDefEq d.uvars [] c.type
      (.foralls (d.params ++ c.fields.map (·.type))
        (.appN (.const T.name (VLevel.params d.uvars))
          (VExpr.bvars d.params.length c.fields.length ++ c.indices))) (.sort u) := by
  have hTall : T ∈ d.allTypes := List.mem_append_left _ hTmem
  obtain ⟨-, hcs⟩ := hd.ctors envT hT T hTall
  have hcW := hcs c hc
  obtain ⟨ps, Ds, hty, htele, hFW, -, -⟩ := hcW.shape
  rw [VInductiveType.typeApp_of_none (hd.types T hTmem).2] at hty
  have hleT : env₀ ≤ envT := VEnv.addConstList_le hT
  have hpt : envT.IsTele d.uvars [] d.params := hd.params.mono hleT
  obtain ⟨hft, hfd⟩ := hFW.tele
  have htAll : envT.IsTele d.uvars [] (d.params ++ c.fields.map (·.type)) :=
    hpt.append (by simpa using hft)
  have hdAll : envT.TeleDefEq d.uvars [] (ps ++ Ds) (d.params ++ c.fields.map (·.type)) :=
    htele.append (by simpa using hfd)
  have hctx : envT.IsDefEqCtx d.uvars [] (ps ++ Ds).reverse
      (d.params ++ c.fields.map (·.type)).reverse := by
    simpa using hI.teleDefEq_defeqCtx henvT hdAll .zero trivial htAll
  have hR : envT.IsType d.uvars (d.params ++ c.fields.map (·.type)).reverse
      (.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices)) := by
    have h := hcW.type
    rw [hty] at h
    obtain ⟨_, ⟨u, hR⟩⟩ := VEnv.IsType.foralls_inv henvT h
    rw [List.append_nil] at hR
    exact ⟨u, hR.defeqDFC henvT hctx⟩
  obtain ⟨_, hdefeq⟩ := hI.teleDefEq_foralls henvT (Γ := []) trivial hdAll htAll
    (by simpa using hR)
  obtain ⟨u, hcty⟩ := hcW.type
  rw [← hty] at hdefeq
  exact ⟨htAll, u, (hI.of_r (Γ := []) trivial ⟨_, hdefeq.symm⟩ hcty).symm⟩

namespace TypingInv
variable (hI : env.TypingInv U) (henv : env.Ordered)
include hI henv

/-- A λ typed at a Π over its own domain has its body typed at the codomain. -/
theorem lam_inv {Γ : List VExpr} {A b B : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.lam A b) (.forallE A B)) : env.HasType U (A :: Γ) b B := by
  obtain ⟨⟨u, hA⟩, B', hb⟩ := VEnv.HasType.lam_inv henv hΓ H
  have hl : env.HasType U Γ (.lam A b) (.forallE A B') := VEnv.HasType.lam hA hb
  obtain ⟨_, hu⟩ := hI.uniq hΓ hl H
  obtain ⟨-, _, hBB⟩ := hI.forallE_inv hΓ ⟨_, hu⟩
  exact .defeqDF hBB hb

theorem lams_inv : ∀ {Γ As b B}, OnCtx Γ (env.IsType U) →
    env.HasType U Γ (.lams As b) (.foralls As B) → env.HasType U (As.reverse ++ Γ) b B
  | _, [], _, _, _, h => h
  | Γ, A :: As, b, B, hΓ, h => by
    obtain ⟨hA, -⟩ := VEnv.HasType.lam_inv henv hΓ h
    have := lams_inv (Γ := A :: Γ) ⟨hΓ, hA⟩ (hI.lam_inv henv hΓ h)
    simpa using this

end TypingInv

end VEnv

/-- Each field lives in its declared sort, over the parameters and the fields before it. -/
theorem VInductDecl.FieldsWF.fieldTy {d : VInductDecl} {env : VEnv} {Γ k Ds fs}
    (H : d.FieldsWF env Γ k Ds fs) : ∀ {i f}, fs[i]? = some f →
      env.HasType d.uvars (((fs.take i).map (·.type)).reverse ++ Γ) f.type (.sort f.level) := by
  induction H with
  | nil => simp
  | cons _ h2 _ _ _ _ _ ih =>
    intro i f hf
    cases i with
    | zero => simp at hf; subst hf; simpa using h2
    | succ i =>
      have := ih (i := i) (by simpa using hf)
      simpa [List.take_succ_cons] using this

theorem VInductDecl.iotaRule_mem {d : VInductDecl} {q j : Nat} {c : VConstructor}
    (h : d.allCtors[q]? = some (j, c)) :
    d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c ∈ d.iotaRules :=
  List.mem_map.2 ⟨((j, c), q), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl⟩

theorem VInductDecl.recConst_mem {d : VInductDecl} {j : Nat} {T : VInductiveType}
    (h : d.allTypes[j]? = some T) :
    (d.recName j, ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j T⟩) ∈ d.recConsts :=
  List.mem_map.2 ⟨(T, j), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl⟩

theorem VInductDecl.length_recLevels {d : VInductDecl} : d.recLevels.length = d.uvars := by
  unfold VInductDecl.recLevels; split <;> simp

theorem VInductDecl.recName_of_types {d : VInductDecl} {j : Nat} {T : VInductiveType}
    (h : d.types[j]? = some T) : d.recName j = Lean.mkRecName T.name := by
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 h
  simp [VInductDecl.recName, hlt, e]

theorem VExpr.appN_const_ne_appN_bvar {n : Name} {ls : List VLevel} {i : Nat} :
    ∀ {xs ys : List VExpr}, VExpr.appN (.const n ls) xs ≠ .appN (.bvar i) ys
  | xs, ys, h => by
    rcases List.eq_nil_or_concat xs with rfl | ⟨xs', x, rfl⟩ <;>
      rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y, rfl⟩
    · cases h
    · simp [VExpr.appN_append_singleton] at h
    · simp [VExpr.appN_append_singleton] at h
    · simp only [List.concat_eq_append, VExpr.appN_append_singleton] at h
      exact VExpr.appN_const_ne_appN_bvar (VExpr.app.inj h).1
  termination_by xs => xs.length

/-- A constructor of one of the block's own types is among `ctors`, at the same position. -/
theorem VInductDecl.ctors_getElem?_of_allCtors {d : VInductDecl} {q j : Nat} {c : VConstructor}
    (h : d.allCtors[q]? = some (j, c)) (hj : j < d.types.length) : d.ctors[q]? = some (j, c) := by
  have e : d.allCtors = d.ctors ++
      ((d.aux.zipIdx d.types.length).map fun (T, j) => T.ctors.map (j, ·)).flatten := by
    simp only [VInductDecl.allCtors, VInductDecl.allTypes, VInductDecl.ctors, List.zipIdx_append,
      List.map_append, List.flatten_append, Nat.zero_add]
  rw [e] at h
  rcases Nat.lt_or_ge q d.ctors.length with hq | hq
  · rwa [List.getElem?_append_left hq] at h
  · rw [List.getElem?_append_right hq] at h
    have hm := List.mem_of_getElem? h
    simp only [List.mem_flatten, List.mem_map] at hm
    obtain ⟨_, ⟨⟨T, i⟩, hT, rfl⟩, hc⟩ := hm
    obtain ⟨_, -, he⟩ := List.mem_map.1 hc
    cases he
    exact absurd (List.mem_zipIdx hT).1 (Nat.not_le.2 hj)

namespace Labelled
set_option linter.unusedSectionVars false
open VEnv
variable [LModel]

theorem iotaRule_lhs_eq {d : VInductDecl} {q j : Nat} {Tj : VInductiveType} {c : VConstructor}
    (hj : d.allTypes[j]? = some Tj) (hn : Tj.nested = none) :
    (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).lhs =
      .lams (iotaCtx d c)
        (.appN (.const (d.recName j) (VLevel.params d.recUVars)) (iotaArgs d c)) := by
  simp [VInductDecl.iotaRule, iotaArgs, iotaCtx, VInductDecl.ctorAppAt, List.getOpt_eq_getElem?, hj,
    VInductiveType.ctorApp_of_none hn, VInductDecl.recConst, List.append_assoc]

theorem iotaRule_type_eq {d : VInductDecl} {q j : Nat} {Tj : VInductiveType} {c : VConstructor}
    (hj : d.allTypes[j]? = some Tj) (hn : Tj.nested = none) :
    (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).type =
      .foralls (iotaCtx d c) (iotaTy d j c) := by
  simp [VInductDecl.iotaRule, iotaTy, iotaCtx, VInductDecl.ctorAppAt, List.getOpt_eq_getElem?, hj,
    VInductiveType.ctorApp_of_none hn]

/-- A recursor's name determines its block and position: it is its type's name with `rec`
appended, and the type's name determines its block. -/
theorem RecSpec0.unique {rn d j Tj d' j' Tj'} (h : RecSpec0 rn d j Tj)
    (h' : RecSpec0 rn d' j' Tj') : d' = d ∧ j' = j ∧ Tj' = Tj := by
  have e := (VInductDecl.recName_of_types h.ind.type).symm.trans
    (h.name.trans (h'.name.symm.trans (VInductDecl.recName_of_types h'.ind.type)))
  simp only [Lean.mkRecName, Lean.Name.mkStr, Lean.Name.str.injEq, and_true] at e
  have e2 := h.ind.inducts.symm.trans (e ▸ h'.ind.inducts)
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  exact ⟨rfl, rfl, Option.some.inj (h'.ind.type.symm.trans h.ind.type)⟩

theorem RecSpec.of_spec0 {rn d j Tj} (h : RecSpec0 rn d j Tj) : RecSpec rn d j Tj :=
  ⟨h, fun h' => h.unique h'⟩

/-- **A recursor of a well-formed block that eliminates into every sort, at one of the block's own
types, satisfies `RecSpec0`**, given unique typing and Π-injectivity in `envT` and `envR`, its
block's constructor specs, and that its name is no constructor's. -/
theorem RecSpec0.of_block {env₀ envT envC envR : VEnv} {d : VInductDecl} {j : Nat}
    {Tj : VInductiveType} (hd : d.WF env₀) (hg : d.GeneratedWF env₀)
    (hT : env₀.addConstList d.typeConsts = some envT)
    (hC : envT.addConstList d.ctorConsts = some envC)
    (hR : envC.addConstList d.recConsts = some envR)
    (henvT : envT.Ordered) (hinvT : ∀ U, envT.TypingInv U)
    (henvR : envR.Ordered) (hinvR : ∀ U, envR.TypingInv U) (hle : envR ≤ LModel.env)
    (hiota : ∀ df ∈ d.iotaRules, LModel.env.defeqs df)
    (hlarge : d.LargeElim) (hind : IndSpec Tj.name d j Tj)
    (hctors : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) → CtorSpec c.name d j Tj c)
    (hnot : ∀ {d' t' T' c'}, ¬CtorSpec0 (d.recName j) d' t' T' c') :
    RecSpec0 (d.recName j) d j Tj := by
  have hTmem : Tj ∈ d.types := List.mem_of_getElem? hind.type
  have hn : Tj.nested = none := (hd.types Tj hTmem).2
  have hj : d.allTypes[j]? = some Tj := VInductDecl.allTypes_getElem?_of_types hind.type
  have hjl : j < d.types.length := (List.getElem?_eq_some_iff.1 hind.type).1
  have hleC : envC ≤ envR := VEnv.addConstList_le hR
  have hleTR : envT ≤ envR := (VEnv.addConstList_le hC).trans hleC
  have hgen := hg envT envC envR hT hC hR
  -- the recursor's type is its telescope
  have hRty : envR.IsType d.recUVars [] (.foralls (recArgTys0 d j Tj) (recCod d j Tj)) := by
    have := (hgen.1 _ (VInductDecl.recConst_mem hj)).mono hleC
    rwa [recType_eq] at this
  obtain ⟨htele, hcod⟩ := VEnv.IsType.foralls_inv henvR hRty
  have hcR : envR.constants (d.recName j) =
      some ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j Tj⟩ :=
    VEnv.addConstList_constants_of_mem hR (VInductDecl.recConst_mem hj)
  -- an iota rule's typings, under its binders
  have hrule {q c} (hq : d.allCtors[q]? = some (j, c)) :
      OnCtx (iotaCtx d c).reverse (envR.IsType d.recUVars) ∧
      (VExpr.appN (.const (d.recName j) (VLevel.params d.recUVars)) (iotaArgs d c)).WF envR
        d.recUVars (iotaCtx d c).reverse ∧
      (iotaBody d q c).WF envR d.recUVars (iotaCtx d c).reverse := by
    obtain ⟨hl, hr⟩ := hgen.2 _ (VInductDecl.iotaRule_mem hq)
    have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
        d.recUVars := by simp [VInductDecl.iotaRule]
    rw [hu, iotaRule_lhs_eq hj hn] at hl
    rw [hu, iotaRule_rhs] at hr
    obtain ⟨h1, h2⟩ := VExpr.WF.lams_inv henvR (Γ := []) trivial ⟨_, hl⟩
    obtain ⟨-, h3⟩ := VExpr.WF.lams_inv henvR (Γ := []) trivial ⟨_, hr⟩
    have h1 := h1.onCtx (Γ := []) trivial
    simp only [List.append_nil] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hRls {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) :
      envR.HasType LModel.U [] (.const (d.recName j) ls)
        (.foralls (recArgTys d j Tj ls) (recCod d j Tj)) ∧
      ∃ u, envR.HasType LModel.U [] (.foralls (recArgTys d j Tj ls) (recCod d j Tj)) (.sort u) := by
    have h := VEnv.HasType.const (Γ := []) hcR hls hlen
    rw [recType_eq, instL_foralls, recCod_instL] at h
    obtain ⟨u, hX⟩ := hRty.instL hls
    rw [instL_foralls, recCod_instL] at hX
    exact ⟨h, u, hX⟩
  refine ⟨hind, hn, hlarge, rfl, hnot, hle.constants hcR, ?_, ?_, hctors, ?_,
    fun hq => hiota _ (VInductDecl.iotaRule_mem hq), fun hq => ?_, fun hq => ?_,
    fun {q c} hq => ?_, fun {q c} hq => ?_, ?_, ?_⟩
  · have := htele.onCtx (Γ := []) trivial
    simp only [List.append_nil] at this
    exact this.mono fun h => h.mono hle
  · obtain ⟨u, h⟩ := hcod
    exact ⟨u, by simpa using h.mono hle⟩
  · intro q q' c h1 h2
    have hnd : (d.ctors.map (·.2.name)).Nodup := by
      have := VEnv.addConstList_nodup hC
      simpa [VInductDecl.ctorConsts, Function.comp_def] using this
    have hnd' : d.ctors.Nodup :=
      hnd.of_map (·.2.name) fun _ _ h e => h (congrArg (·.2.name) e)
    have h1' := VInductDecl.ctors_getElem?_of_allCtors h1 hjl
    have h2' := VInductDecl.ctors_getElem?_of_allCtors h2 hjl
    obtain ⟨hq, e1⟩ := List.getElem?_eq_some_iff.1 h1'
    obtain ⟨hq', e⟩ := List.getElem?_eq_some_iff.1 h2'
    exact (List.Nodup.getElem_inj hnd').1 (e.trans e1.symm).symm
  · exact (hrule hq).1.mono fun h => h.mono hle
  · obtain ⟨B, h⟩ := (hrule hq).2.2
    exact ⟨B, h.mono hle⟩
  · -- the right side under its binders, at the rule's type
    obtain ⟨-, hr⟩ := hgen.2 _ (VInductDecl.iotaRule_mem hq)
    have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
        d.recUVars := by simp [VInductDecl.iotaRule]
    rw [hu, iotaRule_rhs, iotaRule_type_eq hj hn] at hr
    have := (hinvR d.recUVars).lams_inv henvR (Γ := []) trivial hr
    rw [List.append_nil] at this
    exact this.mono hle
  · -- a field's type, from the constructor's check in `envT`
    intro k f hf
    obtain ⟨-, hcs⟩ := hd.ctors envT hT Tj (List.mem_append_left _ hTmem)
    obtain ⟨_, _, -, -, hFW, -, -⟩ := (hcs c (hctors hq).1.mem).shape
    have h := hFW.fieldTy hf
    have e : teleCtx (d.params ++ c.fields.map (·.type)) (d.params.length + k) =
        ((c.fields.take k).map (·.type)).reverse ++ d.params.reverse := by
      simp [teleCtx, List.take_append, List.map_take, List.take_of_length_le]
    rw [e]
    exact h.mono ((VEnv.addConstList_le hC).trans hleC |>.trans hle)
  · -- the recursor's arguments, by inverting its application
    intro q c ls hq hls hlen
    obtain ⟨hΓ0, ⟨_, hL⟩, -⟩ := hrule hq
    have hΓ := hΓ0.instL hls
    have hL' := hL.instL hls
    rw [List.map_reverse] at hΓ hL'
    simp only [instL_appN, VExpr.instL, VLevel.inst_map_id hlen] at hL'
    obtain ⟨hf0, u, hX⟩ := hRls hls hlen
    have hcl : (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).ClosedN :=
      VEnv.IsDefEq.closedN henvR hX trivial
    have hf : envR.HasType LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
        (.const (d.recName j) ls)
        ((VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).subst Subst.dflt) := by
      rw [hcl.subst_eq Subst.Fixes.zero]; exact hf0.weak0 henvR
    have hAs := VEnv.isTele_of_foralls henvR hX
    have hc := hctors hq
    have hlenA : ((iotaArgs d c).map (·.instL ls)).length = (recArgTys d j Tj ls).length := by
      simp [iotaArgs, recArgTys, recArgTys0, VInductDecl.recBinders, VInductDecl.motiveTypes,
        VInductDecl.minorTypes, hc.1.indLen, bvars]
    have W := (hinvR LModel.U).appN_invT henvR hΓ hf .nil hAs ⟨_, hL'⟩ hlenA
    exact ⟨hlenA, hlenA, by simpa using W.mono hle⟩
  · -- the constructor's arguments, by inverting its application
    intro q c ls hq hls hlen
    obtain ⟨hΓ0, ⟨_, hL⟩, -⟩ := hrule hq
    have hΓ := hΓ0.instL hls
    have hL' := hL.instL hls
    rw [List.map_reverse] at hΓ hL'
    simp only [instL_appN, VExpr.instL, VLevel.inst_map_id hlen] at hL'
    rw [iotaArgs_split, VExpr.appN_append_singleton] at hL'
    obtain ⟨_, _, -, hmaj⟩ := VExpr.WF.app_inv henvR hΓ ⟨_, hL'⟩
    have hc := hctors hq
    have hcC : envR.constants c.name = some ⟨d.uvars, c.type⟩ :=
      hleC.constants <| VEnv.addConstList_constants_of_mem hC <|
        List.mem_map.2 ⟨(j, c), VInductDecl.mem_ctors_iff.2 ⟨Tj, hind.type, hc.1.mem⟩, rfl⟩
    obtain ⟨-, u, hdef⟩ := ctor_defeq_of_block hd hT henvT (hinvT d.uvars) hTmem hc.1.mem
    have hlsc : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
      simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact VLevel.WF.inst hls
    have hlenc : (d.recLevels.map (·.inst ls)).length = d.uvars := by
      simp [VInductDecl.length_recLevels]
    have hdef' := (hdef.instL hlsc).mono hleTR
    rw [instL_foralls] at hdef'
    change envR.IsDefEq _ _ _ (.foralls (ctorArgTys d c (d.recLevels.map (·.inst ls))) _) _ at hdef'
    have hf0 := hdef'.defeqDF (VEnv.HasType.const (Γ := []) hcC hlsc hlenc)
    have hX := hdef'.hasType.2
    have hcl := VEnv.IsDefEq.closedN henvR hX trivial
    have hf : envR.HasType LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
        (.const c.name (d.recLevels.map (·.inst ls)))
        ((VExpr.foralls (ctorArgTys d c (d.recLevels.map (·.inst ls)))
          ((VExpr.appN (.const Tj.name (VLevel.params d.uvars))
            (VExpr.bvars d.params.length c.fields.length ++ c.indices)).instL
              (d.recLevels.map (·.inst ls)))).subst Subst.dflt) := by
      rw [hcl.subst_eq Subst.Fixes.zero]; exact hf0.weak0 henvR
    have hAs := VEnv.isTele_of_foralls henvR hX
    have hlenA : (iotaCtorArgs d c).length = (ctorArgTys d c (d.recLevels.map (·.inst ls))).length := by
      simp [iotaCtorArgs, bvars, ctorArgTys]
    have W := (hinvR LModel.U).appN_invT henvR hΓ hf .nil hAs ⟨_, hmaj⟩ hlenA
    exact ⟨hlenA, hlenA, by simpa using W.mono hle⟩

end Labelled
end Lean4Lean
