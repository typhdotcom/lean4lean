import Lean4Lean.Theory.Typing.Labelled.AuxSpecs
import Lean4Lean.Theory.Typing.Labelled.SoundOn

/-!
# The iota rules of a block, at the block's step

What a block's iota rules need, read off the environments its declaration builds: a block that
eliminates only into `Prop` has motives ending in `Prop`, so each rule's type is a Π-type into a
proposition (`iotaRule_type_sort_zero`).
-/

namespace Lean4Lean
open VExpr Labelled

namespace VEnv
variable {env : VEnv} {U : Nat}

/-- A Π-telescope into a proposition is a proposition. -/
theorem IsTele.foralls_sort_zero : ∀ {Γ As b}, env.IsTele U Γ As →
    env.HasType U (As.reverse ++ Γ) b (.sort .zero) →
    ∃ w, env.HasType U Γ (.foralls As b) (.sort w) ∧ w ≈ .zero
  | _, [], _, .nil, h => ⟨_, h, VLevel.equiv_def'.2 rfl⟩
  | _, _ :: _, _, .cons ⟨_, hA⟩ t, h => by
    obtain ⟨w, hw, e⟩ := IsTele.foralls_sort_zero t (by simpa using h)
    exact ⟨_, .forallE hA hw, VLevel.imax_eq_zero.2 e⟩

/-- A head of type `Π As, Sort v`, applied to as many arguments as a well-formed application
takes, is typed at `Sort v`. -/
theorem TypingInv.appN_sort (hI : env.TypingInv U) (henv : env.Ordered) {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) {f : VExpr} {As : List VExpr} {v : VLevel} {as : List VExpr}
    (hf : env.HasType U Γ f (.foralls As (.sort v))) (hwf : (f.appN as).WF env U Γ)
    (hlen : as.length = As.length) : env.HasType U Γ (f.appN as) (.sort v) := by
  have hAs := ((VEnv.IsDefEq.isType henv hΓ hf).foralls_inv henv).1
  have W := hI.appN_invT henv hΓ (τ := .id) (by rwa [VExpr.subst_id]) (Ctx.SubstEq.id henv hΓ)
    hAs hwf hlen
  have := HasType.appN_subst henv hΓ hf hlen W
  simpa [VExpr.subst] using this

end VEnv

/-- The `j`th motive's type, weakened, is a Π over as many binders as the type has indices, then
its major premise, into the motive's sort. -/
theorem motiveType_liftN_form {d : VInductDecl} {ls : List VLevel} {v : VLevel} {j : Nat}
    {T : VInductiveType} (n : Nat) : ∃ As B,
    (d.motiveType ls v j T).liftN n = .foralls (As ++ [B]) (.sort v) ∧
      As.length = T.indices.length := by
  refine ⟨liftTele n (liftTele j (T.indices.map (·.instL ls))) 0,
    (T.typeApp ls (bvars d.params.length (j + T.indices.length)) (bvars T.indices.length 0)).liftN
      n (liftTele j (T.indices.map (·.instL ls))).length, ?_, by simp⟩
  simp only [VInductDecl.motiveType]
  rw [liftN_foralls, VExpr.foralls_append, Nat.zero_add]
  rfl

namespace VInductDecl
variable {d : VInductDecl}

theorem mem_iotaRules {df : VDefEq} (h : df ∈ d.iotaRules) : ∃ q j c,
    d.allCtors[q]? = some (j, c) ∧
      df = d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c := by
  obtain ⟨⟨⟨j, c⟩, q⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨q, j, c, List.mk_mem_zipIdx_iff_getElem?.1 hm, rfl⟩

theorem motiveLevel_of_not_large (h : ¬d.LargeElim) : d.motiveLevel = .zero := by
  simp [motiveLevel, h]

theorem recUVars_of_not_large (h : ¬d.LargeElim) : d.recUVars = d.uvars := by
  simp [recUVars, h]

end VInductDecl

/-- **An iota rule's type, of a block that eliminates only into `Prop`, is a proposition** in
any ordered environment with unique typing and Π-injectivity that types its right side. -/
theorem iotaRule_type_sort_zero {E : VEnv} {d : VInductDecl} (henv : E.Ordered)
    (hI : E.TypingInv d.uvars) (hl : ¬d.LargeElim) {q j : Nat} {c : VConstructor}
    {Tj : VInductiveType} (hTj : d.allTypes[j]? = some Tj)
    (hlen : c.indices.length = Tj.indices.length)
    (hdf : E.HasType d.uvars []
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).rhs
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).type) :
    ∃ w, E.HasType d.uvars []
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).type (.sort w) ∧
      w ≈ .zero := by
  have hT := VEnv.IsDefEq.isType henv (Γ := []) trivial hdf
  have hTy : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).type =
      .foralls (iotaCtx d c) (.appN (.bvar (c.fields.length + d.allCtors.length +
        (d.allTypes.length - 1 - j)))
        (c.indices.map (fun e => (e.instL d.recLevels).reseat
          (d.allTypes.length + d.allCtors.length) c.fields.length c.fields.length 0 0) ++
          [d.ctorAppAt j c d.recLevels
            (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length))
            (bvars c.fields.length 0)])) := by
    simp only [VInductDecl.iotaRule, iotaCtx, VExpr.appN_append_singleton]
  rw [hTy] at hT ⊢
  obtain ⟨hTele, hB⟩ := VEnv.IsType.foralls_inv henv hT
  rw [List.append_nil] at hB
  have hΓ : OnCtx (iotaCtx d c).reverse (E.IsType d.uvars) := by
    have := hTele.onCtx (Γ := []) trivial; simpa using this
  -- the motive's variable
  have hj : j < d.allTypes.length := (List.getElem?_eq_some_iff.1 hTj).1
  have hAl : (iotaCtx d c).length = recNB d + c.fields.length := by
    simp [iotaCtx, VInductDecl.recBinders, VInductDecl.motiveTypes, VInductDecl.minorTypes, recNB]
    omega
  have hi : d.params.length + j < (iotaCtx d c).length := by rw [hAl]; simp [recNB]; omega
  have hlk := Lookup.reverse_append (iotaCtx d c) (Γ := []) _ hi
  rw [List.append_nil] at hlk
  obtain ⟨hm, hmot⟩ := VInductDecl.getElem_motiveTypes (d := d) (ls := d.recLevels)
    (v := d.motiveLevel) hTj
  have e1' : (iotaCtx d c)[d.params.length + j]? =
      some (d.motiveType d.recLevels d.motiveLevel j Tj) := by
    unfold iotaCtx VInductDecl.recBinders
    rw [List.getElem?_append_left (by simp [VInductDecl.motiveTypes, VInductDecl.minorTypes]; omega),
      List.getElem?_append_left (by simp [VInductDecl.motiveTypes]; omega),
      List.getElem?_append_right (by simp)]
    simp [List.getElem?_eq_getElem hm, hmot]
  have e1 : (iotaCtx d c)[d.params.length + j]'hi =
      d.motiveType d.recLevels d.motiveLevel j Tj :=
    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans e1')
  rw [e1, hAl, show recNB d + c.fields.length - 1 - (d.params.length + j) =
      c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j) by simp [recNB]; omega]
    at hlk
  obtain ⟨As, B, hX, hAs⟩ := motiveType_liftN_form (d := d) (ls := d.recLevels)
    (v := d.motiveLevel) (j := j) (T := Tj) (recNB d + c.fields.length - (d.params.length + j))
  rw [hX, VInductDecl.motiveLevel_of_not_large hl] at hlk
  have hbody := hI.appN_sort henv hΓ (.bvar hlk) (let ⟨_, h⟩ := hB; ⟨_, h⟩)
    (by simp [hAs, hlen])
  exact VEnv.IsTele.foralls_sort_zero hTele (by simpa using hbody)
theorem Ctx.LiftN.tele {n : Nat} : ∀ (As : List VExpr) {k : Nat} {Γ Γ' : List VExpr},
    Ctx.LiftN n k Γ Γ' →
    Ctx.LiftN n (k + As.length) (As.reverse ++ Γ) ((liftTele n As k).reverse ++ Γ')
  | [], _, _, _, W => by simpa [liftTele] using W
  | A :: As, k, Γ, Γ', W => by
    have := Ctx.LiftN.tele As (k := k + 1) (W.succ (A := A))
    simpa [liftTele, Nat.add_assoc, Nat.add_comm 1] using this

namespace VEnv

/-- A recursor's name is no constructor's: a constructor's declared type ends in its type
former, a recursor's in its motive. -/
theorem WF.rec_not_ctor [M : LModel] (hwf : M.env.WF) {s d t j Tj}
    (hs : M.env.inducts s = some (d, t)) (hj : d.allTypes[j]? = some Tj) {d' t' T' c'}
    (H : CtorSpec0 (d.recName j) d' t' T' c') : False := by
  have e := H.const.symm.trans ((hwf.recBlock hs).1 j Tj hj)
  simp only [Option.some.injEq, VConstant.mk.injEq] at e
  obtain ⟨env₀, envT, -, hdW, hT, -, T'', hT'', -⟩ := hwf.inducts H.ind.inducts
  cases H.ind.type.symm.trans hT''
  have hTmem := List.mem_of_getElem? H.ind.type
  have hcW := ((hdW.ctors envT hT T' (List.mem_append_left _ hTmem)).2 c' H.mem)
  obtain ⟨ps, Ds, hty, -⟩ := hcW.shape
  rw [VInductiveType.typeApp_of_none (hdW.types T' hTmem).2] at hty
  rw [hty, recType_eq] at e
  have := (VExpr.foralls_inj' (fun _ _ => VExpr.appN_const_ne_forallE)
    (fun _ _ h => by unfold recCod at h; cases h) e.2).2
  unfold recCod at this
  rw [← VExpr.appN_append_singleton] at this
  exact VExpr.appN_const_ne_appN_bvar this

end VEnv

namespace Labelled
variable [LModel]

/-- A field's type in an iota rule's context, at the field's sort, from its typing in `E`. -/
theorem iotaCtx_field_sort_env {E : VEnv} (hE : E.Ordered) {d : VInductDecl} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {c : VConstructor}
    {k : Nat} {f : VField} (hk : c.fields[k]? = some f)
    (hfield : E.HasType d.uvars
      (teleCtx (d.params ++ c.fields.map (·.type)) (d.params.length + k)) f.type (.sort f.level)) :
    ∃ A, Lookup ((iotaCtx d c).map (·.instL ls)).reverse (c.fields.length - 1 - k) A ∧
      E.HasType LModel.U ((iotaCtx d c).map (·.instL ls)).reverse A
        (.sort (f.level.inst (d.recLevels.map (·.inst ls)))) := by
  have hL : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact VLevel.WF.inst hls
  generalize hLd : d.recLevels.map (·.inst ls) = L at hL
  have h0 := hfield.instL hL
  have e0 : (teleCtx (d.params ++ c.fields.map (·.type)) (d.params.length + k)).map (·.instL L) =
      ((c.fields.take k).map (·.type.instL L)).reverse ++ (d.params.map (·.instL L)).reverse := by
    simp [teleCtx, List.take_append, List.map_take, List.take_of_length_le, List.map_reverse,
      Function.comp_def]
  rw [e0] at h0
  -- the binders before the fields
  have hrb : (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) =
      d.params.map (·.instL L) ++
        (d.motiveTypes d.recLevels d.motiveLevel ++ d.minorTypes d.recLevels).map (·.instL ls) := by
    simp [VInductDecl.recBinders, List.map_map, Function.comp_def, instL_instL, ← hLd]
  have hMQ : ((d.motiveTypes d.recLevels d.motiveLevel ++ d.minorTypes d.recLevels).map
      (·.instL ls)).length = d.allTypes.length + d.allCtors.length := by
    simp [VInductDecl.motiveTypes, VInductDecl.minorTypes]
  have W0 := Ctx.LiftN.zero (n := d.allTypes.length + d.allCtors.length)
    (Γ := (d.params.map (·.instL L)).reverse)
    ((d.motiveTypes d.recLevels d.motiveLevel ++ d.minorTypes d.recLevels).map (·.instL ls)).reverse
    (by rw [List.length_reverse, hMQ])
  have W1 := Ctx.LiftN.tele ((c.fields.take k).map (·.type.instL L)) W0
  have h1 := h0.weakN hE W1
  -- the later fields
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have hkl : (List.map (·.type.instL L) (c.fields.take k)).length = k := by
    simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
  rw [Nat.zero_add, hkl] at h1
  change E.HasType _ _ _ (.sort (c.fields[k].level.inst L)) at h1
  have hsplit : c.fields = c.fields.take k ++ c.fields[k] :: c.fields.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  generalize hX : (c.fields[k].type.instL L).liftN (d.allTypes.length + d.allCtors.length) k = X
    at h1
  generalize hR : liftTele (d.allTypes.length + d.allCtors.length)
    ((c.fields.drop (k + 1)).map (·.type.instL L)) (k + 1) = R
  have hctx : ((iotaCtx d c).map (·.instL ls)).reverse = R.reverse ++ X ::
      ((liftTele (d.allTypes.length + d.allCtors.length)
        ((c.fields.take k).map (·.type.instL L))).reverse ++
        ((d.motiveTypes d.recLevels d.motiveLevel ++ d.minorTypes d.recLevels).map
          (·.instL ls)).reverse ++ (d.params.map (·.instL L)).reverse) := by
    rw [iotaCtx_instL, hrb, hLd]
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.map_cons]
    rw [liftTele_append]
    simp [liftTele, ← hX, ← hR, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  have hRlen : R.length = c.fields.length - 1 - k := by
    rw [← hR]; simp; omega
  refine ⟨(X.lift).liftN R.length, ?_, ?_⟩
  · rw [hctx, ← hRlen]
    simpa using Lookup.append_left R.reverse (Lookup.zero (ty := X) (Γ := _))
  · rw [hctx, liftN_liftN]
    have := h1.weakN hE (Ctx.LiftN.zero (n := 1 + R.length) (R.reverse ++ [X])
      (by simp; omega))
    simp only [VExpr.liftN, List.singleton_append, List.append_assoc] at this ⊢
    exact this

/-- **Semantic typings of arguments along a telescope, from `SoundOn` an environment** typing
them there. -/
theorem teleSem_of_env {E : VEnv} (hS : SoundOn E) (hE : E.Ordered) {Γ Ts args : List VExpr}
    (hΓE : OnCtx Γ (E.IsType LModel.U)) (hTE : OnCtx Ts.reverse (E.IsType LModel.U))
    (hal : args.length = Ts.length)
    (W : VEnv.Ctx.SubstEq E LModel.U Γ (Subst.dflt.consList args) (Subst.dflt.consList args)
      Ts.reverse) :
    (∀ r < Ts.length, SoundTy Γ (args.getD r default)
      ((teleEntry Ts r).subst (Subst.dflt.consList (args.take r)))) ∧
    (∀ r < Ts.length, TypedAt Γ ((teleEntry Ts r).subst (Subst.dflt.consList (args.take r))) .type) ∧
    (∀ r < Ts.length, (teleEntry Ts r).Pinned (teleCtx Ts r)) := by
  have hle := hS.le
  have hΓ : ⊢ Γ := hΓE.mono fun h => h.mono hle
  have sound := fun {Γ' t A} (hΓE : OnCtx Γ' (E.IsType LModel.U)) (h : E.HasType LModel.U Γ' t A) =>
    VEnv.IsDefEq.soundOn hS hE hΓE (hΓE.mono fun h => h.mono hle) h
  have hentry : ∀ r (hr : r < Ts.length), OnCtx (teleCtx Ts r) (E.IsType LModel.U) ∧
      ∃ u, E.HasType LModel.U (teleCtx Ts r) (teleEntry Ts r) (.sort u) := by
    intro r hr
    have e := List.take_append_drop r Ts
    rw [List.drop_eq_getElem_cons hr] at e
    have hT := hTE; rw [← e] at hT
    have hte : teleEntry Ts r = Ts[r] := by simp [teleEntry, List.getElem?_eq_getElem hr]
    rw [hte]
    have : OnCtx ((Ts.drop (r + 1)).reverse ++ Ts[r] :: teleCtx Ts r) (E.IsType LModel.U) := by
      simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, teleCtx] using hT
    exact ⟨(onCtx_append_right this).1, (onCtx_append_right this).2⟩
  have hpre : ∀ r, r ≤ Ts.length →
      VEnv.Ctx.SubstEq E LModel.U Γ (Subst.dflt.consList (args.take r))
        (Subst.dflt.consList (args.take r)) (teleCtx Ts r) := by
    intro r hr
    have W' := W
    rw [← List.take_append_drop r Ts, ← List.take_append_drop r args, List.reverse_append,
      Subst.consList_append] at W'
    exact VEnv.Ctx.SubstEq.dropList (by simp only [List.length_drop, hal])
      (by simp only [List.length_drop, hal]) W'
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have hdf := VEnv.Ctx.SubstEq.getElemDF (Δ := []) _ rfl (by rw [List.append_nil]; exact W)
      hal hal r (by omega) (by omega) hr
    have hte : teleEntry Ts r = Ts[r] := by simp [teleEntry, List.getElem?_eq_getElem hr]
    rw [hte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (VEnv.IsDefEq.soundOn hS hE hΓE hΓ hdf).ty
  · obtain ⟨hc, u, hA⟩ := hentry r hr
    have hA' := hA.substDF hE hc hΓE (hpre r (Nat.le_of_lt hr))
    exact ((sound hΓE hA').ty.isTypeAt (hA'.mono hle)).1
  · obtain ⟨hc, u, hA⟩ := hentry r hr
    exact (sound hc hA).pin

/-- **The head's semantic facts, from `SoundOn` an environment** in which its arguments are typed
along the head constructor's telescope. -/
theorem HeadSem.of_env {E : VEnv} (hS : SoundOn E) (hE : E.Ordered) {d : VInductDecl}
    {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel} {dH : VInductDecl}
    {cH : VConstructor}
    (hΓE : OnCtx ((iotaCtx d c).map (·.instL ls)).reverse (E.IsType LModel.U))
    (hTE : OnCtx (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) (E.IsType LModel.U))
    (hal : (iotaHeadArgs d Tj c ls).length =
      (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length)
    (W : VEnv.Ctx.SubstEq E LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
      (Subst.dflt.consList (iotaHeadArgs d Tj c ls))
      (Subst.dflt.consList (iotaHeadArgs d Tj c ls))
      (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))) :
    HeadSem d Tj c ls dH cH := by
  have hle := hS.le
  have hΓ : ⊢ ((iotaCtx d c).map (·.instL ls)).reverse := hΓE.mono fun h => h.mono hle
  have hTs : OnCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).reverse
      (E.IsType LModel.U) := hTE
  have sound := fun {Γ t A} (hΓE : OnCtx Γ (E.IsType LModel.U)) (h : E.HasType LModel.U Γ t A) =>
    VEnv.IsDefEq.soundOn hS hE hΓE (hΓE.mono fun h => h.mono hle) h
  have hentry : ∀ r (hr : r < (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length),
      OnCtx (teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r)
        (E.IsType LModel.U) ∧
      ∃ u, E.HasType LModel.U (teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r)
        (teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r) (.sort u) := by
    intro r hr
    have e := List.take_append_drop r (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))
    rw [List.drop_eq_getElem_cons hr] at e
    have hT := hTs; rw [← e] at hT
    have hte : teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r =
        (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))[r] := by
      simp [teleEntry, List.getElem?_eq_getElem hr]
    rw [hte]
    have : OnCtx (((ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).drop (r + 1)).reverse ++
        (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))[r] ::
        teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r)
        (E.IsType LModel.U) := by
      simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, teleCtx] using hT
    exact (onCtx_append_right this).1 |> fun h => ⟨h, (onCtx_append_right this).2⟩
  have hpre : ∀ r, r ≤ (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length →
      VEnv.Ctx.SubstEq E LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
        (Subst.dflt.consList ((iotaHeadArgs d Tj c ls).take r))
        (Subst.dflt.consList ((iotaHeadArgs d Tj c ls).take r))
        (teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r) := by
    intro r hr
    have W' := W
    rw [ctorTele, ← List.take_append_drop r (ctorArgTys dH cH (headLvls Tj (d.recLevels.map
      (·.inst ls)))), ← List.take_append_drop r (iotaHeadArgs d Tj c ls), List.reverse_append,
      Subst.consList_append] at W'
    exact VEnv.Ctx.SubstEq.dropList (by simp only [List.length_drop, hal]) (by simp only [List.length_drop, hal]) W'
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have hdf := VEnv.Ctx.SubstEq.getElemDF (Δ := []) _ rfl (by rw [List.append_nil]; exact W)
      hal hal r (by omega) (by omega) hr
    have hte : teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r =
        (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))[r] := by
      simp [teleEntry, List.getElem?_eq_getElem hr]
    rw [hte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (VEnv.IsDefEq.soundOn hS hE hΓE hΓ hdf).ty
  · obtain ⟨hc, u, hA⟩ := hentry r hr
    have hA' := hA.substDF hE hc hΓE (hpre r (Nat.le_of_lt hr))
    exact ((sound hΓE hA').ty.isTypeAt (hA'.mono hle)).1
  · obtain ⟨hc, u, hA⟩ := hentry r hr
    exact (sound hc hA).pin

/-- An own type's iota rule's left side, at levels, in the block's `envR`: its binders, the
recursor's telescope, and the recursor's arguments typed along it. -/
theorem iotaArgs_envR {env₀ envT envC envR : VEnv} {d : VInductDecl} {j : Nat}
    {Tj : VInductiveType} (hd : d.WF env₀) (hg : d.GeneratedWF env₀)
    (hT : env₀.addConstList d.typeConsts = some envT)
    (hC : envT.addConstList d.ctorConsts = some envC)
    (hR : envC.addConstList d.recConsts = some envR)
    (henvR : envR.Ordered) (hinvR : ∀ U, envR.TypingInv U) (hj : d.types[j]? = some Tj)
    {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) :
    OnCtx ((iotaCtx d c).map (·.instL ls)).reverse (envR.IsType LModel.U) ∧
    OnCtx (recArgTys d j Tj ls).reverse (envR.IsType LModel.U) ∧
    ((iotaArgs d c).map (·.instL ls)).length = (recArgTys d j Tj ls).length ∧
    VEnv.Ctx.SubstEq envR LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
      (Subst.dflt.consList ((iotaArgs d c).map (·.instL ls)))
      (Subst.dflt.consList ((iotaArgs d c).map (·.instL ls))) (recArgTys d j Tj ls).reverse := by
  have hTmem : Tj ∈ d.types := List.mem_of_getElem? hj
  have hn : Tj.nested = none := (hd.types Tj hTmem).2
  have hjA : d.allTypes[j]? = some Tj := VInductDecl.allTypes_getElem?_of_types hj
  have hleC : envC ≤ envR := VEnv.addConstList_le hR
  have hgen := hg envT envC envR hT hC hR
  have hRty : envR.IsType d.recUVars [] (.foralls (recArgTys0 d j Tj) (recCod d j Tj)) := by
    have := (hgen.1 _ (VInductDecl.recConst_mem hjA)).mono hleC
    rwa [recType_eq] at this
  have hcR : envR.constants (d.recName j) =
      some ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j Tj⟩ :=
    VEnv.addConstList_constants_of_mem hR (VInductDecl.recConst_mem hjA)
  obtain ⟨hl, -⟩ := hgen.2 _ (VInductDecl.iotaRule_mem hq)
  have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
      d.recUVars := by simp [VInductDecl.iotaRule]
  rw [hu, iotaRule_lhs_eq hjA hn] at hl
  obtain ⟨h1, h2⟩ := VExpr.WF.lams_inv henvR (Γ := []) trivial ⟨_, hl⟩
  have h1 := h1.onCtx (Γ := []) trivial
  simp only [List.append_nil] at h1 h2
  have hΓ := h1.instL hls
  obtain ⟨_, hL⟩ := h2
  have hL' := hL.instL hls
  rw [List.map_reverse] at hΓ hL'
  simp only [instL_appN, VExpr.instL, VLevel.inst_map_id hlen] at hL'
  have h := VEnv.HasType.const (Γ := []) hcR hls hlen
  rw [recType_eq, instL_foralls, recCod_instL] at h
  obtain ⟨u, hX⟩ := hRty.instL hls
  rw [instL_foralls, recCod_instL] at hX
  have hcl : (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).ClosedN :=
    VEnv.IsDefEq.closedN henvR hX trivial
  have hf : envR.HasType LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
      (.const (d.recName j) ls)
      ((VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).subst Subst.dflt) := by
    rw [hcl.subst_eq Subst.Fixes.zero]; exact h.weak0 henvR
  have hAs := VEnv.isTele_of_foralls henvR hX
  obtain ⟨T', hT', hcm⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq)
  cases hjA.symm.trans hT'
  have hlenI := ((hd.ctors envT hT Tj (List.mem_append_left _ hTmem)).2 c hcm).indices.1
  have hlenA : ((iotaArgs d c).map (·.instL ls)).length = (recArgTys d j Tj ls).length := by
    simp [iotaArgs, recArgTys, recArgTys0, VInductDecl.recBinders, VInductDecl.motiveTypes,
      VInductDecl.minorTypes, hlenI, bvars]
  have W := (hinvR LModel.U).appN_invT henvR hΓ hf .nil hAs ⟨_, hL'⟩ hlenA
  refine ⟨hΓ, ?_, hlenA, by simpa using W⟩
  have := (hAs.onCtx (Γ := []) trivial)
  simpa [recArgTys] using this

omit [LModel] in
theorem idxOfBVar_of_mem : ∀ {es : List VExpr} {v : Nat}, .bvar v ∈ es → ∃ i, idxOfBVar es v = some i
  | [], _, h => nomatch h
  | .bvar k :: es, v, h => by
    simp only [idxOfBVar]
    split
    · exact ⟨_, rfl⟩
    · rename_i hk
      rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd rfl hk
      · obtain ⟨i, hi⟩ := idxOfBVar_of_mem h; exact ⟨i + 1, by simp [hi]⟩
  | .sort _ :: es, v, h | .const _ _ :: es, v, h | .app _ _ :: es, v, h
  | .lam _ _ :: es, v, h | .forallE _ _ :: es, v, h | .proj _ _ _ :: es, v, h => by
    simp only [idxOfBVar]
    rcases List.mem_cons.1 h with h | h
    · cases h
    · obtain ⟨i, hi⟩ := idxOfBVar_of_mem h; exact ⟨i + 1, by simp [hi]⟩

/-- **An index field's type is its index's**, at the result's earlier arguments: the
constructor's result is typed at the type former's telescope, in the block's `envT`. -/
theorem fieldKind_of_block {env₀ envT : VEnv} {d : VInductDecl} {j : Nat} {Tj : VInductiveType}
    {c : VConstructor} (hd : d.WF env₀) (hT : env₀.addConstList d.typeConsts = some envT)
    (henvT : envT.Ordered) (hinvT : ∀ U, envT.TypingInv U) (hj : d.types[j]? = some Tj)
    (hc : c ∈ Tj.ctors) {k i : Nat} {f : VField} (hf : c.fields[k]? = some f)
    (hi : fieldIdx c k = some i) :
    ∃ u, envT.IsDefEq d.uvars (d.params ++ c.fields.map (·.type)).reverse
      (f.type.liftN (c.fields.length - k))
      ((teleEntry (d.params ++ Tj.indices) (d.params.length + i)).subst
        (Subst.dflt.consList ((VExpr.bvars d.params.length c.fields.length ++ c.indices).take
          (d.params.length + i))))
      (.sort u) := by
  have hTmem : Tj ∈ d.types := List.mem_of_getElem? hj
  have hle0 := VEnv.addConstList_le hT
  have hI := hinvT d.uvars
  obtain ⟨htele, u, hdef⟩ := VEnv.ctor_defeq_of_block hd hT henvT hI hTmem hc
  have hΓc : OnCtx (d.params ++ c.fields.map (·.type)).reverse (envT.IsType d.uvars) := by
    simpa using htele.onCtx (Γ := []) trivial
  obtain ⟨-, w, hbody⟩ := VEnv.IsType.foralls_inv henvT ⟨_, hdef.hasType.2⟩
  rw [List.append_nil] at hbody
  -- the type former's arguments at the result
  have hTc : envT.constants Tj.name = some ⟨d.uvars, Tj.type⟩ :=
    VEnv.addConstList_constants_of_mem hT (List.mem_map.2 ⟨Tj, hTmem, rfl⟩)
  have hTd : envT.IsDefEqU d.uvars [] Tj.type
      (.foralls (d.params ++ Tj.indices) (.sort d.level)) := (hd.typeDefEq Tj hTmem).mono hle0
  obtain ⟨uT, hTty, -⟩ := henvT.isType.1 hTc
  have hc0 := VEnv.HasType.const0 hTc ⟨uT, hTty⟩
  have hd3 : envT.IsDefEq d.uvars [] (.foralls (d.params ++ Tj.indices) (.sort d.level)) Tj.type
      (.sort uT) := hI.of_r trivial hTd.symm hTty
  have hf0 := hd3.symm.defeqDF hc0
  have hX := hd3.hasType.1
  have hcl := VEnv.IsDefEq.closedN henvT hX trivial
  have hf1 : envT.HasType d.uvars (d.params ++ c.fields.map (·.type)).reverse
      (.const Tj.name (VLevel.params d.uvars))
      ((VExpr.foralls (d.params ++ Tj.indices) (.sort d.level)).subst Subst.dflt) := by
    rw [hcl.subst_eq Subst.Fixes.zero]; exact hf0.weak0 henvT
  have hAs := VEnv.isTele_of_foralls henvT hX
  have hlenI := ((hd.ctors envT hT Tj (List.mem_append_left _ hTmem)).2 c hc).indices.1
  have hl : (VExpr.bvars d.params.length c.fields.length ++ c.indices).length =
      (d.params ++ Tj.indices).length := by simp [bvars, hlenI]
  have W := hI.appN_invT henvT hΓc hf1 .nil hAs ⟨_, hbody⟩ hl
  simp only [List.append_nil] at W
  -- the index's entry
  have hiI : i < c.indices.length := (List.getElem?_eq_some_iff.1 (idxOfBVar_spec hi)).1
  have hr : d.params.length + i < (d.params ++ Tj.indices).length := by simp; omega
  have hdf := VEnv.Ctx.SubstEq.getElemDF (Δ := []) (τ := Subst.dflt) (τ' := Subst.dflt) _ rfl
    (by rw [List.append_nil]; exact W) hl hl (d.params.length + i) (by omega) (by omega) hr
  have e1 : (VExpr.bvars d.params.length c.fields.length ++ c.indices)[d.params.length + i]'(by
      omega) = .bvar (c.fields.length - 1 - k) := by
    rw [List.getElem_append_right (by simp [bvars])]
    simp only [length_bvars, Nat.add_sub_cancel_left]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (idxOfBVar_spec hi))
  rw [e1] at hdf
  have hte : teleEntry (d.params ++ Tj.indices) (d.params.length + i) =
      (d.params ++ Tj.indices)[d.params.length + i] := by
    simp [teleEntry, List.getElem?_eq_getElem hr]
  rw [← hte] at hdf
  -- the field variable's type
  have hk : k < c.fields.length := (List.getElem?_eq_some_iff.1 hf).1
  have hlk := Lookup.reverse_append (c.fields.map (·.type)) (Γ := d.params.reverse) k
    (by simpa using hk)
  simp only [List.length_map, List.getElem_map] at hlk
  rw [← List.reverse_append] at hlk
  have hbv : envT.HasType d.uvars (d.params ++ c.fields.map (·.type)).reverse
      (.bvar (c.fields.length - 1 - k)) ((c.fields[k].type).liftN (c.fields.length - k)) :=
    .bvar hlk
  obtain ⟨u', e⟩ := hI.uniq hΓc hbv hdf
  rw [show f = c.fields[k] from (Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hf)).symm]
  exact ⟨u', e⟩

/-- **A structure with η of a block's own type has its projections allowed**: when its sort may be
zero, its fields are proofs, since it has no indices (`LargeElimOK`). -/
theorem headProjAllowed_own {E : VEnv} {d : VInductDecl} (hdW : d.WF E) (hl : d.LargeElim)
    {rn j Tj} (hr : RecSpec rn d j Tj) (hj : d.types[j]? = some Tj) {c : VConstructor}
    (hcs : CtorSpec c.name d j Tj c)
    (hη : Tj.ctors.length = 1 ∧ Tj.indices = [] ∧ d.isRec = false) {ls : List VLevel} :
    HeadProjAllowed d Tj ls c := by
  intro dH' tH' TH' cH' hcs' k _ hnz
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
  rw [headLvls_of_none hr.1.nested] at hnz ⊢
  have hcm := hcs.1.mem
  rcases hdW.largeElim hl with hnz' | ⟨T, hT1, -, hc⟩
  · exact absurd (fun ns => by rw [VLevel.eval_inst]; exact hnz' _) hnz
  have hj0 := hj
  rw [hT1] at hj0
  obtain rfl : j = 0 := by cases j <;> simp at hj0 ⊢
  obtain rfl : T = Tj := by simpa using hj0
  have hci : c.indices = [] :=
    List.eq_nil_of_length_eq_zero (by rw [hcs.1.indLen, hη.2.1]; rfl)
  have hz : ∀ (i : Nat) (f : VField), c.fields[i]? = some f →
      f.level.inst (d.recLevels.map (·.inst ls)) ≈ VLevel.zero := by
    intro i f hf
    cases h0 : f.level.isZero
    · exfalso
      rcases hc with hc | ⟨c', hc, hfk⟩
      · simp [hc] at hcm
      simp only [hc, List.mem_singleton] at hcm
      subst hcm
      have := hfk i f (by rwa [List.getOpt_eq_getElem?]) fun e => by rw [VLevel.isZero_iff.2 e] at h0; cases h0
      rw [hci] at this; cases this
    · exact VLevel.inst_congr_l (VLevel.isZero_iff.1 h0)
  exact ⟨fun f hf => hz k f (by rwa [← List.getOpt_eq_getElem?]), fun i _ f hf => .inl (hz i f (by rwa [← List.getOpt_eq_getElem?]))⟩

/-- **A structure with η at an auxiliary type's head has its projections allowed**: a block with
auxiliary types that eliminates into every sort is never a proposition, and the head's sort is the
block's (`LargeElimOK`). -/
theorem headProjAllowed_aux {E : VEnv} {d : VInductDecl} (hdW : d.WF E) (hl : d.LargeElim)
    {rn j Tj} (hr0 : RecSpecA0 rn d j Tj) (hTj : d.allTypes[j]? = some Tj)
    (hjt : d.types.length ≤ j) {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) :
    HeadProjAllowed d Tj ls c := by
  intro dH' tH' TH' cH' hcs' k _ hnz
  exfalso
  obtain ⟨dH₁, tH₁, TH₁, cH₁, hcs₁, hH₁⟩ := hr0.head hq
  obtain ⟨-, -, hlev, -⟩ := hH₁ hls hlen
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs₁.unique hcs'
  rcases hdW.largeElim hl with hnz' | ⟨T, -, haux, -⟩
  · exact hnz fun ns => by
      rw [VLevel.equiv_def.1 hlev ns, VLevel.eval_inst]; exact hnz' _
  · have := (List.getElem?_eq_some_iff.1 hTj).1
    simp [VInductDecl.allTypes, haux] at this; omega

/-- **A block's iota rules at its step are sound**, at every level, given their sides'
soundness. The block's specs are read in its `envT` and `envR`, its semantic facts from
`SoundOn envR`. -/
theorem blockIota {ds : List VDecl} {E E' envT envC envR : VEnv} {d : VInductDecl}
    (hw : VEnv.WF' ds E) (hdW : d.WF E) (hgW : d.GeneratedWF E)
    (hT : E.addConstList d.typeConsts = some envT)
    (hC : envT.addConstList d.ctorConsts = some envC)
    (hR : envC.addConstList d.recConsts = some envR)
    (hB : (envR.addDefEqList d.iotaRules).addBlock d = some E')
    (henvT : envT.Ordered) (hinvT : ∀ U, envT.TypingInv U)
    (henvR : envR.Ordered) (hinvR : ∀ U, envR.TypingInv U) (hsuR : ∀ U, VEnv.SortUniq envR U)
    (hle : E' ≤ LModel.env) (hfin : ∃ dsF, VEnv.WF' dsF LModel.env) (hSR : SoundOn envR)
    (hnames : ∀ n ∈ (d.ctorConsts ++ d.recConsts).map (·.1),
      LModel.δ n = none ∧ LModel.env.inducts n = none)
    (hnamesE : ∀ {s d' t T c}, E.inducts s = some (d', t) → d'.types[t]? = some T →
      c ∈ T.ctors → LModel.δ c.name = none ∧ LModel.env.inducts c.name = none)
    (hcspecE : ∀ {s d' t T c}, E.inducts s = some (d', t) → d'.types[t]? = some T →
      c ∈ T.ctors → CtorSpec c.name d' t T c)
    (hcdefE : ∀ {s d' t T c}, E.inducts s = some (d', t) → d'.types[t]? = some T →
      c ∈ T.ctors → E.IsDefEqU d'.uvars [] c.type
        (.foralls (d'.params ++ c.fields.map (·.type))
          (.appN (.const T.name (VLevel.params d'.uvars))
            (VExpr.bvars d'.params.length c.fields.length ++ c.indices))))
    {s t} (hs : E'.inducts s = some (d, t)) {df : VDefEq} (hdf : df ∈ d.iotaRules)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = df.uvars)
    (ihL : Sound [] (df.lhs.instL ls) (df.lhs.instL ls) (df.type.instL ls))
    (ihR : Sound [] (df.rhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
  obtain ⟨dsF, hF⟩ := hfin
  have hwfM : LModel.env.WF := ⟨_, hF⟩
  have hwE : E.WF := ⟨_, hw⟩
  have hleC : envC ≤ envR := VEnv.addConstList_le hR
  have hleTC : envT ≤ envC := VEnv.addConstList_le hC
  have hleR' : envR ≤ E' := VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
  have hleRM : envR ≤ LModel.env := hleR'.trans hle
  have hleTM : envT ≤ LModel.env := hleTC.trans (hleC.trans hleRM)
  have hleE : E ≤ envR := (VEnv.addConstList_le hT).trans (hleTC.trans hleC)
  have hsM : LModel.env.inducts s = some (d, t) := hle.inducts hs
  have hiotaM : ∀ df ∈ d.iotaRules, LModel.env.defeqs df := fun df hdf =>
    ((VEnv.addBlock_le hB).trans hle).defeqs (VEnv.addDefEqList_defeqs_of_mem hdf)
  have hgen := hgW envT envC envR hT hC hR
  obtain ⟨q, j, c, hq', rfl⟩ := VInductDecl.mem_iotaRules hdf
  obtain ⟨Tj, hTj, hcm⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq')
  have hrn := hnames (d.recName j)
    (List.mem_map.2 ⟨_, List.mem_append_right _ (VInductDecl.recConst_mem hTj), rfl⟩)
  by_cases hl : ¬d.LargeElim
  · -- a block that eliminates only into `Prop`: the rule's type is a proposition
    have hlenc := ((hdW.ctors envT hT Tj (List.mem_of_getElem? hTj)).2 c hcm).indices.1
    have hu' : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
        d.uvars := by
      simp [VInductDecl.iotaRule, VInductDecl.recUVars_of_not_large hl]
    have hdfR := (hgen.2 _ hdf).2
    rw [hu'] at hdfR
    obtain ⟨w, hw, hw0⟩ := iotaRule_type_sort_zero henvR (hinvR d.uvars) hl hTj hlenc hdfR
    have hw' := hw.instL hls
    have hS := VEnv.IsDefEq.soundOn hSR henvR (Γ := []) trivial trivial hw'
    exact sound_of_proofs (VLevel.WF.inst hls) (VLevel.inst_congr_l hw0) (hw'.mono hleRM) hS.ty
      ihL.ty ihR.ty
  replace hl : d.LargeElim := Decidable.of_not_not hl
  have hlen' : ls.length = d.recUVars := by simpa [VInductDecl.iotaRule] using hlen
  have hpL := ihL.pin
  have hpR := ihR.pin
  by_cases hjt : ¬j < d.types.length
  · -- an auxiliary type's
    have hjt' : d.types.length ≤ j := by omega
    have hnotOwn : ∀ {d' j' Tj'}, ¬RecSpec0 (d.recName j) d' j' Tj' := fun {d' j' Tj'} H => by
      obtain ⟨rfl, rfl⟩ := VEnv.WF.recName_inj hwfM hsM H.ind.inducts hTj
        (VInductDecl.allTypes_getElem?_of_types H.ind.type) H.name.symm
      have := (List.getElem?_eq_some_iff.1 H.ind.type).1
      omega
    obtain ⟨hr0, hhead⟩ := RecSpecA0.of_env henvR hinvR hsuR hleRM hwE hdW hT
      (hleTC.trans hleC) (VEnv.addConstList_constants_of_mem hR (VInductDecl.recConst_mem hTj))
      (fun hq => hgen.2 _ (VInductDecl.iotaRule_mem hq))
      (fun hq => hiotaM _ (VInductDecl.iotaRule_mem hq)) ⟨s, t, hsM⟩
      (fun H => VEnv.WF.rec_not_ctor hwfM hsM hTj H) hnotOwn (hwfM.allCtorNames_nodup hsM) hcspecE
      (fun h1 h2 h3 => (hcdefE h1 h2 h3).mono hleE) hl hTj hjt'
    have hr : RecSpecA (d.recName j) d j Tj := by
      refine ⟨hr0, fun {d' j' Tj'} H => ?_⟩
      obtain ⟨s', t', hs'⟩ := H.blk
      obtain ⟨rfl, rfl⟩ := VEnv.WF.recName_inj hwfM hs' hsM H.ty hTj H.name
      exact ⟨rfl, rfl, Option.some.inj (H.ty.symm.trans hTj)⟩
    obtain ⟨-, dH, tH, TH, cH, hcs, hindH, -⟩ := hhead hq' hls hlen'
    have hcn := hnamesE (hindH ▸ rfl : E.inducts TH.name = some (dH, tH)) hcs.1.ind.type hcs.1.mem
    rw [hcs.1.name] at hcn
    have hsem : ∀ {dH' tH' TH' cH'}, CtorSpec c.name dH' tH' TH' cH' →
        HeadSem d Tj c ls dH' cH' := fun {dH' tH' TH' cH'} hcs' => by
      obtain ⟨hΓE, dH, tH, TH, cH, hcs, -, hTE, hal, W⟩ := hhead hq' hls hlen'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
      exact HeadSem.of_env hSR henvR hΓE hTE hal W
    by_cases hη : TH.ctors.length = 1 ∧ TH.indices = [] ∧ dH.isRec = false
    · -- a structure with η at the head: its projections are allowed, the block's sort never
      -- being zero
      have hpa : HeadProjAllowed d Tj ls c := headProjAllowed_aux hdW hl hr0 hTj hjt' hq' hls hlen'
      have hE : IsEtaIota (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c)
          ls :=
        ⟨_, d, j, Tj, q, c, .inr hr, hq', rfl, hrn.1, hrn.2, hcn.1, hcn.2, hr0.rel hls,
          ⟨dH, tH, TH, cH, hcs, hη⟩, hpa, fun _ _ => hsem⟩
      exact hE.soundEq hls hlen hpL hpR ihR.ty
    have hne : ¬IsEtaCtor c.name := fun ⟨d', t', T', c', hcs', h1, h2, h3⟩ => by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
      exact hη ⟨h1, h2, h3⟩
    have hA : IsAuxIota (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c) ls :=
      ⟨_, d, j, Tj, q, c, hr, hq', rfl, hrn.1, hrn.2, hcn.1, hcn.2, hne,
        fun hlen₀ {dH' tH' TH' cH'} hcs' => by
          obtain ⟨hΓE, dH, tH, TH, cH, hcs, -, hTE, hal, W⟩ := hhead hq' hls hlen₀
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
          exact HeadSem.of_env hSR henvR hΓE hTE hal W⟩
    exact hA.soundEq hls hlen hpL hpR ihR.ty
  replace hjt : j < d.types.length := Decidable.of_not_not hjt
  -- an own type's
  have hj : d.types[j]? = some Tj := by
    rwa [VInductDecl.allTypes, List.getElem?_append_left hjt] at hTj
  have hcspec : ∀ {t' T' c'}, d.types[t']? = some T' → c' ∈ T'.ctors →
      CtorSpec c'.name d t' T' c' := by
    intro t' T' c' ht hc'
    have hsT := hwfM.inducts_getElem hsM ht
    have hconst := hwfM.ctor_constant hsM (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc'⟩)
    exact hF.ctorSpec rfl hsT ht hc'
      (CtorSpec0.of_block hdW hT henvT hinvT hleTM (IndSpec.of_wf hwfM hsT ht) hc' hconst)
  have hsT := hwfM.inducts_getElem hsM hj
  have hr : RecSpec (d.recName j) d j Tj :=
    RecSpec.of_spec0 (RecSpec0.of_block hdW hgW hT hC hR henvT hinvT henvR hinvR hleRM hiotaM hl
      (IndSpec.of_wf hwfM hsT hj) (fun {q' c'} hq => by
        obtain ⟨T', hT', hc'⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq)
        cases hTj.symm.trans hT'
        exact hcspec hj hc')
      (fun H => VEnv.WF.rec_not_ctor hwfM hsM hTj H))
  have hcs := hcspec hj hcm
  cases hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel
  · -- a proposition instance: one type with one constructor, its rule `IsC1Iota`
    have hcn := hnames c.name (List.mem_map.2 ⟨_, List.mem_append_left _
      (List.mem_map.2 ⟨_, VInductDecl.mem_ctors_iff.2 ⟨_, hj, hcm⟩, rfl⟩), rfl⟩)
    rcases hdW.largeElim hl with hnz | ⟨T, hT1, haux, hc⟩
    · rw [hnz.rel_inst] at hrel; cases hrel
    have hj0 := hj
    rw [hT1] at hj0
    obtain rfl : j = 0 := by cases j <;> simp at hj0 ⊢
    obtain rfl : T = Tj := by simpa using hj0
    have hall : d.allCtors = T.ctors.map (0, ·) := by
      rw [VInductDecl.allCtors_of_aux haux]
      simp [VInductDecl.ctors, hT1]
    rcases hc with hc | ⟨c', hc, hfk⟩
    · simp [hc] at hcm
    simp only [hc, List.mem_singleton] at hcm
    subst hcm
    have hs1 : d.allCtors = [(0, c)] := by rw [hall, hc]; rfl
    -- the fields: proofs, or indices at their index's type
    have hkind : ∀ k f, c.fields[k]? = some f → FieldKind d T ls c k f := by
      intro k f hf
      cases h0 : (f.level.inst (d.recLevels.map (·.inst ls))).isZero
      · have hnz : ¬f.level ≈ .zero := fun e => by
          have := VLevel.inst_congr_l (ls := d.recLevels.map (·.inst ls)) e
          rw [VLevel.isZero_iff.2 this] at h0; cases h0
        obtain ⟨i, hi⟩ := idxOfBVar_of_mem (hfk k f (by rwa [List.getOpt_eq_getElem?]) hnz)
        obtain ⟨u, D⟩ := fieldKind_of_block hdW hT henvT hinvT hj (by rw [hc]; simp) hf hi
        exact .inr ⟨i, u, hi, D.mono hleTM⟩
      · exact .inl (VLevel.isZero_iff.1 h0)
    obtain ⟨hΓE, hTE, hal, W⟩ := iotaArgs_envR hdW hgW hT hC hR henvR hinvR hj hq' hls hlen'
    have hΓ : ⊢ ((iotaCtx d c).map (·.instL ls)).reverse := hΓE.mono fun h => h.mono hleRM
    have hPS : PropSem d 0 T c ls := fun _ => teleSem_of_env hSR henvR hΓE hTE hal W
    -- the proofs' types are typed at sorts `≈ zero`
    have hsort : ∀ k (f : VField) A, c.fields[k]? = some f →
        f.level.inst (d.recLevels.map (·.inst ls)) ≈ VLevel.zero →
        Lookup ((iotaCtx d c).map (·.instL ls)).reverse (c.fields.length - 1 - k) A →
        ∃ u, u ≈ .zero ∧ TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A (.sort u) := by
      intro k f A hf h0 hlk
      have hTall : T ∈ d.allTypes := List.mem_append_left _ (List.mem_of_getElem? hj)
      obtain ⟨_, _, -, -, hFW, -, -⟩ := ((hdW.ctors envT hT T hTall).2 c (by rw [hc]; simp)).shape
      have h := hFW.fieldTy hf
      have e : teleCtx (d.params ++ c.fields.map (·.type)) (d.params.length + k) =
          ((c.fields.take k).map (·.type)).reverse ++ d.params.reverse := by
        simp [teleCtx, List.take_append, List.map_take, List.take_of_length_le]
      obtain ⟨A', hlk', hA'⟩ := iotaCtx_field_sort_env henvR hls hf
        (by rw [e]; exact h.mono (hleTC.trans hleC))
      cases hlk.uniq hlk'
      exact ⟨_, h0, (VEnv.IsDefEq.soundOn hSR henvR hΓE hΓ hA').ty.typedAt⟩
    have hC1 : IsC1Iota (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q 0 c) ls :=
      ⟨_, d, 0, T, q, c, hr, hq', rfl, hrn.1, hrn.2, hcn.1, hcn.2,
        .inr ⟨hrel, hs1, hkind, hPS, hsort⟩⟩
    exact hC1.soundEq hls hlen hpL hpR ihR.ty
  have hcn := hnames c.name (List.mem_map.2 ⟨_, List.mem_append_left _
    (List.mem_map.2 ⟨_, VInductDecl.mem_ctors_iff.2 ⟨_, hj, hcm⟩, rfl⟩), rfl⟩)
  by_cases hη : Tj.ctors.length = 1 ∧ Tj.indices = [] ∧ d.isRec = false
  · -- a structure with η: its projections are allowed, its fields being proofs where its sort
    -- may be zero
    have hpa : HeadProjAllowed d Tj ls c := headProjAllowed_own hdW hl hr hj hcs hη
    have hE : IsEtaIota (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c)
        ls :=
      ⟨_, d, j, Tj, q, c, .inl hr, hq', rfl, hrn.1, hrn.2, hcn.1, hcn.2, hrel,
        ⟨d, j, Tj, c, hcs, hη⟩, hpa, fun h => absurd hr.1 h.1.notOwn⟩
    exact hE.soundEq hls hlen hpL hpR ihR.ty
  have hne : ¬IsEtaCtor c.name := fun ⟨d', t', T', c', hcs', h1, h2, h3⟩ => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
    exact hη ⟨h1, h2, h3⟩
  have hC1 : IsC1Iota (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c) ls :=
    ⟨_, d, j, Tj, q, c, hr, hq', rfl, hrn.1, hrn.2, hcn.1, hcn.2, .inl ⟨hrel, hne⟩⟩
  exact hC1.soundEq hls hlen hpL hpR ihR.ty

end Labelled
end Lean4Lean
