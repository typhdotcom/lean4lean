import Lean4Lean.Theory.Typing.Labelled.RecSpecs
import Lean4Lean.Theory.Typing.Labelled.RecIotaAuxFrom

/-!
# Auxiliary recursors' specs, from the environments of their block

The facts `RecSpecA0` is built from, read off typing derivations with unique typing and
Π-injectivity: the arguments of a constant applied at a telescope type
(`TypingInv.args_of_const`), an auxiliary constructor's fields as the earlier constructor's
(`VInductDecl.auxFields`) and the label transport they give (`Labelled.auxLab_iff`,
`Labelled.auxLab_relevel`), the auxiliary type's sort (`VInductDecl.aux_level_equiv`), and the
uniqueness of recursor and constructor names across a well-formed environment.
-/

namespace Lean4Lean
open VExpr Labelled

theorem VLevel.IsNeverZero.rel_inst {l : VLevel} (h : l.IsNeverZero) (L : List VLevel) :
    (Univ.mk (l.inst L)).rel = true := by
  rw [Univ.rel_mk]
  cases e : (l.inst L).isZero
  · rfl
  · have := VLevel.equiv_def.1 (VLevel.isZero_iff.1 e) []
    rw [VLevel.eval_inst] at this
    exact absurd this (h _)


namespace VEnv

/-- A constant whose type is definitionally a telescope, applied in a well-formed application:
its arguments are typed along the telescope, given unique typing and Π-injectivity. -/
theorem TypingInv.args_of_const {E : VEnv} {U : Nat} (hI : E.TypingInv U) (henv : E.Ordered)
    {Γ : List VExpr} (hΓ : OnCtx Γ (E.IsType U)) {cn : Name} {ls : List VLevel} {ci : VConstant}
    {As : List VExpr} {B : VExpr} (hc : E.constants cn = some ci)
    (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = ci.uvars)
    (hdef : E.IsDefEqU ci.uvars [] ci.type (.foralls As B)) {args : List VExpr}
    (hwf : (VExpr.appN (.const cn ls) args).WF E U Γ) (hl : args.length = As.length) :
    Ctx.SubstEq E U Γ (Subst.dflt.consList args) (Subst.dflt.consList args)
      ((As.map (·.instL ls)).reverse) := by
  obtain ⟨u, hT, -⟩ := henv.isType.1 hc
  obtain ⟨_, hd⟩ := hdef
  have hd1 := hd.instL hls
  have hT1 := hT.instL hls
  simp only [List.map_nil] at hd1 hT1
  have hd2 : E.IsDefEq U [] ((VExpr.foralls As B).instL ls) (ci.type.instL ls) (.sort (u.inst ls)) :=
    hI.of_r trivial ⟨_, hd1.symm⟩ hT1
  have hc0 : E.HasType U [] (.const cn ls) (ci.type.instL ls) := .const hc hls hlen
  have hc1 : E.HasType U [] (.const cn ls) ((VExpr.foralls As B).instL ls) := hd2.symm.defeqDF hc0
  rw [instL_foralls] at hc1
  have hX := hd2.hasType.1
  rw [instL_foralls] at hX
  have hcl := VEnv.IsDefEq.closedN henv hX trivial
  have hf : E.HasType U Γ (.const cn ls)
      ((VExpr.foralls (As.map (·.instL ls)) (B.instL ls)).subst Subst.dflt) := by
    rw [hcl.subst_eq Subst.Fixes.zero]; exact hc1.weak0 henv
  have hAs := VEnv.isTele_of_foralls henv hX
  have W := hI.appN_invT henv hΓ hf .nil hAs hwf (by simpa using hl)
  simpa using W

end VEnv

namespace VEnv

end VEnv

theorem VEnv.EqUpToLevels.instL' {U U' : Nat} {L : List VLevel} (hL : ∀ l ∈ L, l.WF U') :
    ∀ {e e' : VExpr}, VEnv.EqUpToLevels U e e' → VEnv.EqUpToLevels U' (e.instL L) (e'.instL L)
  | _, _, .bvar => .bvar
  | _, _, .const _ _ h3 => .const (List.forall_mem_map.2 fun _ _ => .inst hL)
      (List.forall_mem_map.2 fun _ _ => .inst hL)
      (List.forall₂_map_left_iff.2 <| List.forall₂_map_right_iff.2 <|
        Lean4Lean.List.Forall₂.imp (fun _ _ h => VLevel.inst_congr_l h) h3)
  | _, _, .sort _ _ h3 => .sort (.inst hL) (.inst hL) (VLevel.inst_congr_l h3)
  | _, _, .app h1 h2 => .app (instL' hL h1) (instL' hL h2)
  | _, _, .lam h1 h2 => .lam (instL' hL h1) (instL' hL h2)
  | _, _, .forallE h1 h2 => .forallE (instL' hL h1) (instL' hL h2)
  | _, _, .proj h => .proj (instL' hL h)

/-- Two Π-telescopes over non-Π bodies equal up to levels have equal lengths, entries equal up to
levels, and bodies equal up to levels. -/
theorem VEnv.EqUpToLevels.foralls_inv₂ {U : Nat} : ∀ {As Bs : List VExpr} {R R' : VExpr},
    (∀ A C, R ≠ .forallE A C) → (∀ A C, R' ≠ .forallE A C) →
    VEnv.EqUpToLevels U (.foralls As R) (.foralls Bs R') →
    As.length = Bs.length ∧ List.Forall₂ (VEnv.EqUpToLevels U) As Bs ∧ VEnv.EqUpToLevels U R R'
  | [], [], _, _, _, _, h => ⟨rfl, .nil, h⟩
  | [], B :: Bs, R, _, hR, _, h => by
    cases R with
    | forallE => exact (hR _ _ rfl).elim
    | _ => cases h
  | A :: As, [], _, R', _, hR', h => by
    cases R' with
    | forallE => exact (hR' _ _ rfl).elim
    | _ => cases h
  | A :: As, B :: Bs, _, _, hR, hR', .forallE h1 h2 => by
    obtain ⟨e, h3, h4⟩ := foralls_inv₂ hR hR' h2
    exact ⟨by simp [e], .cons h1 h3, h4⟩

/-- Two telescopes whose declared domains agree up to levels through a substitution `θ`: each
entry of the first is definitionally the second's under `θ` lifted past the earlier entries. -/
theorem VEnv.TypingInv.tele_of_eqUpToLevels {E : VEnv} {U : Nat} (hI : E.TypingInv U)
    (henv : E.Ordered) :
    ∀ {Γ Ξ : List VExpr} {θ : Subst} {Ds Vs DsI Ws : List VExpr}, OnCtx Γ (E.IsType U) →
      VEnv.Ctx.SubstEq E U Γ θ θ Ξ → E.TeleDefEq U Γ Ds Vs →
      E.TeleDefEq U Ξ DsI Ws → E.IsTele U Ξ Ws → Ds.length = DsI.length →
      (∀ k (h1 : k < Ds.length) (h2 : k < DsI.length),
        VEnv.EqUpToLevels U Ds[k] (DsI[k].subst (θ.liftN k))) →
      Vs.length = Ws.length ∧ ∀ k (h1 : k < Vs.length) (h2 : k < Ws.length),
        ∃ u, E.IsDefEq U ((Vs.take k).reverse ++ Γ) (Ws[k].subst (θ.liftN k)) Vs[k] (.sort u)
  | _, _, _, [], [], [], [], _, _, .nil, .nil, .nil, _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | Γ, Ξ, θ, D :: Ds, V :: Vs, DI :: DsI, W' :: Ws, hΓ, W, .cons ⟨_, hDV⟩ hT, .cons ⟨_, hDW⟩ hTI,
      .cons ⟨u, hW'⟩ hWs, hl, hE => by
    have hE0 := hE 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, Subst.liftN] at hE0
    have h1 : E.IsDefEq U Γ V (DI.subst θ) _ := VEnv.IsDefEq.eqUpToLevels henv hΓ hDV.symm hE0
    have h2 : E.IsDefEq U Γ (DI.subst θ) (W'.subst θ) _ := hDW.substDF henv W.wf hΓ W
    have hWθ : E.HasType U Γ (W'.subst θ) (.sort (u)) := hW'.substDF henv W.wf hΓ W
    obtain ⟨_, e1⟩ := hI.uniq hΓ h1 h2
    have h1' := e1.defeqDF h1
    obtain ⟨_, e2⟩ := hI.uniq hΓ (h1'.trans h2) hWθ
    have h3 : E.IsDefEq U Γ (W'.subst θ) V (.sort u) := (e2.defeqDF (h1'.trans h2)).symm
    have W1 : VEnv.Ctx.SubstEq E U (V :: Γ) θ.lift θ.lift (W' :: Ξ) := W.lift_at henv hW' h3
    have hΓ1 : OnCtx (V :: Γ) (E.IsType U) := ⟨hΓ, _, h3.hasType.2⟩
    obtain ⟨hl', ih⟩ := tele_of_eqUpToLevels hI henv (Ds := Ds) (Vs := Vs) (DsI := DsI) (Ws := Ws)
      hΓ1 W1 hT hTI hWs (by simpa using hl) (fun k h1 h2 => by
        have := hE (k + 1) (by simp; omega) (by simp; omega)
        simpa [Subst.lift_liftN] using this)
    refine ⟨by simp [hl'], fun k h1 h2 => ?_⟩
    cases k with
    | zero => exact ⟨_, by simpa [Subst.liftN] using h3⟩
    | succ k =>
      have := ih k (by simpa using h1) (by simpa using h2)
      simpa [Subst.lift_liftN, List.take_succ_cons] using this

namespace VEnv

theorem nodup_getElem?_inj' {α} : ∀ {l : List α} {i j : Nat} {x : α}, l.Nodup → l[i]? = some x →
    l[j]? = some x → i = j
  | a :: l, 0, 0, _, _, _, _ => rfl
  | a :: l, 0, j + 1, x, h, h1, h2 => by
    cases h1; exact ((List.nodup_cons.1 h).1 (List.mem_of_getElem? h2)).elim
  | a :: l, i + 1, 0, x, h, h1, h2 => by
    cases h2; exact ((List.nodup_cons.1 h).1 (List.mem_of_getElem? h1)).elim
  | a :: l, i + 1, j + 1, x, h, h1, h2 => by
    rw [nodup_getElem?_inj' (List.nodup_cons.1 h).2 h1 h2]

theorem nodup_map_of_inj' {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => .nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj' hf (List.nodup_cons.1 h).2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    cases hf _ _ e; exact (List.nodup_cons.1 h).1 hb

theorem forall₂_names' {R : VConstructor → VConstructor → Prop}
    (hR : ∀ a b, R a b → b.name = a.name) :
    ∀ {l₁ l₂}, List.Forall₂ R l₁ l₂ → l₂.map (·.name) = l₁.map (·.name)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [hR _ _ h, forall₂_names' hR hs]

/-- Constructors of a list of types, each with its position from `k`, are distinct by position and
name when each type's constructor names are. -/
theorem ctorsAt_nodup' (k : Nat) : ∀ (L : List VInductiveType),
    (∀ T ∈ L, (T.ctors.map (·.name)).Nodup) →
    (((L.zipIdx k).map fun (T, j) => T.ctors.map (j, ·)).flatten.map
      fun p => (p.1, p.2.name)).Nodup ∧
    ∀ p ∈ ((L.zipIdx k).map fun (T, j) => T.ctors.map (j, ·)).flatten, k ≤ p.1
  | [], _ => by simp
  | T :: L, H => by
    obtain ⟨ih1, ih2⟩ := ctorsAt_nodup' (k + 1) L fun T hT => H T (.tail _ hT)
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.map_append,
      List.mem_append, List.map_map]
    refine ⟨List.nodup_append.2 ⟨?_, ih1, ?_⟩, ?_⟩
    · have := nodup_map_of_inj' (f := fun n => (k, n)) (fun _ _ e => by cases e; rfl)
        (H T (.head _))
      simpa [List.map_map, Function.comp_def] using this
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨c, -, rfl⟩ := ha
      obtain ⟨p, hp, rfl⟩ := hb
      have := ih2 p hp
      have e := congrArg Prod.fst e
      simp at e; omega
    · rintro p (hp | hp)
      · simp only [List.mem_map] at hp; obtain ⟨c, -, rfl⟩ := hp; exact Nat.le_refl _
      · have := ih2 p hp; omega

theorem allCtors_pos' {d : VInductDecl} (H : ∀ T ∈ d.allTypes, (T.ctors.map (·.name)).Nodup)
    {q q' j : Nat} {c c' : VConstructor} (h1 : d.allCtors[q]? = some (j, c))
    (h2 : d.allCtors[q']? = some (j, c')) (h3 : c.name = c'.name) : q = q' := by
  have hn := (ctorsAt_nodup' 0 d.allTypes H).1
  have h1' : (d.allCtors.map fun p => (p.1, p.2.name))[q]? = some (j, c.name) := by
    simp [h1]
  have h2' : (d.allCtors.map fun p => (p.1, p.2.name))[q']? = some (j, c.name) := by
    simp [h2, h3]
  exact nodup_getElem?_inj' hn h1' h2'

/-- A recorded block's own types have constructors of distinct names. -/
theorem WF.ctorNames_nodup {env : VEnv} (hwf : env.WF) {s d t}
    (hs : env.inducts s = some (d, t)) {T : VInductiveType} (hT : T ∈ d.types) :
    (T.ctors.map (·.name)).Nodup := by
  obtain ⟨_, _, -, -, hadd, -⟩ := hwf.inducts_block hs
  simp only [VEnv.addInduct, Option.bind_eq_bind, Option.bind_eq_some_iff] at hadd
  obtain ⟨_, -, _, hC, -⟩ := hadd
  have hnd := VEnv.addConstList_nodup hC
  simp only [VInductDecl.ctorConsts, VInductDecl.ctors, List.map_map] at hnd
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT
  have hm : T.ctors.map (j, ·) ∈ (d.types.zipIdx.map fun (T, j) => T.ctors.map (j, ·)) :=
    List.mem_map.2 ⟨(T, j), List.mem_zipIdx_iff_getElem?.2 (by simpa using hj), rfl⟩
  have hsub := (List.sublist_flatten_of_mem hm).map (fun p : Nat × VConstructor => p.2.name)
  have := hnd.sublist (by simpa [Function.comp_def] using hsub)
  simpa [Function.comp_def] using this

/-- A recorded block's types, its auxiliary types among them, have constructors of distinct
names. -/
theorem WF.allCtorNames_nodup {env : VEnv} (hwf : env.WF) {s d t}
    (hs : env.inducts s = some (d, t)) : ∀ T ∈ d.allTypes, (T.ctors.map (·.name)).Nodup := by
  intro T hT
  rcases List.mem_append.1 hT with hT | hT
  · exact hwf.ctorNames_nodup hs hT
  obtain ⟨env₀, envT, -, hdW, hTc, hleT, -⟩ := hwf.inducts hs
  obtain ⟨n, -, hAux⟩ := hdW.aux T hT
  obtain ⟨⟨dI, tI, TI, hind, hTI, -, -, -, -, -, hctors⟩⟩ := hAux envT hTc
  have hnd := hwf.ctorNames_nodup (hleT.inducts hind) (List.mem_of_getOpt hTI)
  rwa [forall₂_names' (fun _ _ h => h.1) hctors]

theorem recName_inj' {d : VInductDecl} (h : (d.recConsts.map (·.1)).Nodup) {j j' : Nat}
    {T T' : VInductiveType} (hj : d.allTypes[j]? = some T) (hj' : d.allTypes[j']? = some T')
    (e : d.recName j = d.recName j') : j = j' := by
  have h1 : (d.recConsts.map (·.1))[j]? = some (d.recName j) := by
    simp [VInductDecl.recConsts, List.getElem?_zipIdx, hj]
  have h2 : (d.recConsts.map (·.1))[j']? = some (d.recName j) := by
    simp [VInductDecl.recConsts, List.getElem?_zipIdx, hj', e]
  exact nodup_getElem?_inj' h h1 h2

/-- **Recursor names are unique across a well-formed environment's blocks.** -/
theorem WF.recName_inj {env : VEnv} (henv : env.WF) {s s' d d' t t' j j' T T'}
    (hs : env.inducts s = some (d, t)) (hs' : env.inducts s' = some (d', t'))
    (hj : d.allTypes[j]? = some T) (hj' : d'.allTypes[j']? = some T')
    (e : d.recName j = d'.recName j') : d = d' ∧ j = j' := by
  obtain ⟨ds, H⟩ := henv
  induction H generalizing s s' t t' with
  | empty => cases hs
  | @decl dc env₂ _ env₁ hD hW ih =>
    cases hD with
    | «axiom» _ h1 | «opaque» _ h1 =>
      exact ih (addConst_inducts h1 ▸ hs) (addConst_inducts h1 ▸ hs')
    | «def» _ h1 => exact ih (addConst_inducts h1 ▸ hs) (addConst_inducts h1 ▸ hs')
    | mutualDef _ h1 _ =>
      exact ih (addConsts_inducts h1 ▸ addDefEqs_inducts ▸ hs)
        (addConsts_inducts h1 ▸ addDefEqs_inducts ▸ hs')
    | «example» => exact ih hs hs'
    | quot _ h1 => exact ih (addQuot_inducts h1 ▸ hs) (addQuot_inducts h1 ▸ hs')
    | @induct _ _ d₀ hd hg h1 =>
      simp [addInduct, Option.bind_eq_some_iff] at h1
      obtain ⟨envT, hT, envC, hC, envR, hR, hB⟩ := h1
      have hle1C : env₁ ≤ envC := (addConstList_le hT).trans (addConstList_le hC)
      have hnd := addConstList_nodup hR
      -- an earlier block's recursor is in `envC`, where the new block's recursors are fresh
      have hfresh : ∀ {s d t j T}, env₁.inducts s = some (d, t) → d.allTypes[j]? = some T →
          ∀ {j' T'}, d₀.allTypes[j']? = some T' → d.recName j ≠ d₀.recName j' := by
        intro s d t j T hs hj j' T' hj' e
        have h1 := ((VEnv.WF.recBlock ⟨_, hW⟩ hs).1 j T hj)
        have h2 := addConstList_fresh hR _ (VInductDecl.recConst_mem hj')
        rw [← e, hle1C.constants h1] at h2
        cases h2
      have hold : ∀ {s d t}, (envR.addDefEqList d₀.iotaRules).inducts s = some (d, t) →
          env₁.inducts s = some (d, t) := by
        intro s d t h
        rwa [addDefEqList_inducts, addConstList_inducts hR, addConstList_inducts hC,
          addConstList_inducts hT] at h
      rcases addBlock_inducts hB hs with hs | ⟨rfl, -⟩ <;>
        rcases addBlock_inducts hB hs' with hs' | ⟨rfl, -⟩
      · exact ih (hold hs) (hold hs')
      · exact (hfresh (hold hs) hj hj' e).elim
      · exact (hfresh (hold hs') hj' hj e.symm).elim
      · exact ⟨rfl, recName_inj' hnd hj hj' e⟩

end VEnv

/-- Two Π-telescopes of one length definitionally equal: their bodies are, under the second's
binders. -/
theorem VEnv.TypingInv.foralls_body {E : VEnv} {U : Nat} (hI : E.TypingInv U) (henv : E.Ordered) :
    ∀ {Γ As As' B B'}, OnCtx Γ (E.IsType U) → E.IsTele U Γ As' → As.length = As'.length →
      E.IsDefEqU U Γ (.foralls As B) (.foralls As' B') → E.IsDefEqU U (As'.reverse ++ Γ) B B'
  | _, [], [], _, _, _, _, _, h => by simpa using h
  | Γ, A :: As, A' :: As', B, B', hΓ, .cons ⟨u, hA'⟩ hAs', hl, h => by
    obtain ⟨⟨_, hAA⟩, _, hb⟩ := hI.forallE_inv hΓ h
    have ⟨_, e⟩ := hI.uniq hΓ hAA hA'
    have hAA' : E.IsDefEq U Γ A A' (.sort u) := e.defeqDF hAA
    have hb' := hb.defeqDFC henv (.succ .zero hAA')
    have := foralls_body hI henv (Γ := A' :: Γ) ⟨hΓ, _, hA'⟩ hAs' (by simpa using hl) ⟨_, hb'⟩
    simpa using this

/-- Two sorts definitionally equal, given uniqueness of sorts: their levels are equivalent. -/
theorem VEnv.TypingInv.sort_equiv {E : VEnv} {U : Nat} (hI : E.TypingInv U) (henv : E.Ordered)
    (hsu : ∀ {Γ X u v}, OnCtx Γ (E.IsType U) → E.HasType U Γ X (.sort u) → E.HasType U Γ X (.sort v) →
      u ≈ v)
    {Γ : List VExpr} (hΓ : OnCtx Γ (E.IsType U)) {u v : VLevel}
    (h : E.IsDefEqU U Γ (.sort u) (.sort v)) : u ≈ v := by
  obtain ⟨_, h⟩ := h
  have hu : u.WF U := VEnv.IsDefEq.sort_inv_l henv h
  have hv : v.WF U := VEnv.IsDefEq.sort_inv_r henv h
  have h1 : E.HasType U Γ (.sort u) (.sort (.succ u)) := .sort hu
  have h2 : E.HasType U Γ (.sort v) (.sort (.succ v)) := .sort hv
  have ⟨_, e⟩ := hI.uniq hΓ h h2
  have h3 : E.HasType U Γ (.sort u) (.sort (.succ v)) := e.defeqDF h.hasType.1
  exact VLevel.succ_congr_iff.1 (hsu hΓ h1 h3)

theorem VEnv.TypingInv.trans {E : VEnv} {U : Nat} (hI : E.TypingInv U) {Γ : List VExpr}
    (hΓ : OnCtx Γ (E.IsType U)) {a b c : VExpr} (h1 : E.IsDefEqU U Γ a b)
    (h2 : E.IsDefEqU U Γ b c) : E.IsDefEqU U Γ a c := by
  obtain ⟨_, h1⟩ := h1; obtain ⟨_, h2⟩ := h2
  obtain ⟨_, e⟩ := hI.uniq hΓ h1 h2
  exact ⟨_, (e.defeqDF h1).trans h2⟩

theorem VEnv.Ctx.SubstEq.instL {E : VEnv} {U U' : Nat} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U) {Γ₀ : List VExpr} :
    ∀ {σ σ' Γ}, VEnv.Ctx.SubstEq E U' Γ₀ σ σ' Γ →
      VEnv.Ctx.SubstEq E U (Γ₀.map (·.instL ls)) (σ.instL ls) (σ'.instL ls) (Γ.map (·.instL ls))
  | _, _, _, .nil => .nil
  | _, _, _, .cons W hA hh => by
    refine .cons (instL hls W) (hA.instL hls) ?_
    have := hh.instL hls
    rw [VExpr.instL_subst'] at this
    exact this

/-- A diagonal substitution at levels `ls` is one from it to itself at equivalent levels. -/
theorem VEnv.Ctx.SubstEq.instL_r {E : VEnv} {U U' : Nat} (henv : E.Ordered) {ls ls' : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U) (hls' : ∀ l ∈ ls', l.WF U) (heq : List.Forall₂ (· ≈ ·) ls ls')
    {Γ₀ : List VExpr} (hΓ₀ : OnCtx Γ₀ (E.IsType U')) :
    ∀ {σ Γ}, VEnv.Ctx.SubstEq E U' Γ₀ σ σ Γ →
      VEnv.Ctx.SubstEq E U (Γ₀.map (·.instL ls)) (σ.instL ls) (σ.instL ls') (Γ.map (·.instL ls))
  | _, _, .nil => .nil
  | _, _, .cons W hA hh => by
    refine .cons (instL_r henv hls hls' heq hΓ₀ W) (hA.instL hls) ?_
    have := hh.instL_r henv hΓ₀ hls hls' heq
    rw [VExpr.instL_subst'] at this
    exact this

/-- Substitutions compose along a diagonal one. -/
theorem VEnv.Ctx.SubstEq.comp {E : VEnv} {U : Nat} (henv : E.Ordered) {Δ P : List VExpr}
    (hΔ : OnCtx Δ (E.IsType U)) {σ σ' : VExpr.Subst} (W : VEnv.Ctx.SubstEq E U Δ σ σ' P) :
    ∀ {θ θ' Q}, VEnv.Ctx.SubstEq E U P θ θ' Q → VEnv.Ctx.SubstEq E U Δ (θ.comp σ) (θ'.comp σ') Q
  | _, _, _, .nil => .nil
  | _, _, _, .cons Wθ hA hh => by
    refine .cons (comp henv hΔ W Wθ) hA ?_
    have := hh.substDF henv W.wf hΔ W
    rw [subst_subst] at this
    exact this

theorem VEnv.TeleDefEq.instL' {env : VEnv} {U U' : Nat} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U) : ∀ {Γ As Bs}, env.TeleDefEq U' Γ As Bs →
      env.TeleDefEq U (Γ.map (·.instL ls)) (As.map (·.instL ls)) (Bs.map (·.instL ls))
  | _, [], [], .nil => .nil
  | _, _ :: _, _ :: _, .cons h t => .cons (h.instL hls) (by simpa using TeleDefEq.instL' hls t)

/-- An auxiliary type's sort is equivalent to the earlier type's at the occurrence's levels:
both declared types are telescopes ending in their blocks' sorts, and `AuxWF` relates them. -/
theorem VInductDecl.aux_level_equiv {E : VEnv} {d dI : VInductDecl}
    (hI : ∀ U, E.TypingInv U) (henv : E.Ordered)
    (hsu : ∀ {Γ X u v}, OnCtx Γ (E.IsType d.uvars) → E.HasType d.uvars Γ X (.sort u) →
      E.HasType d.uvars Γ X (.sort v) → u ≈ v)
    {Tj TI : VInductiveType} (hTW : Tj.WF E d) (hTIW : TI.WF E dI)
    (hPT : E.IsTele d.uvars [] d.params) (hPI : E.IsTele dI.uvars [] dI.params)
    {ps : List VExpr} {Bt : VExpr} (hTI : TI.type = .foralls ps Bt)
    (hpsD : E.TeleDefEq dI.uvars [] ps dI.params)
    {ps' : List VExpr} {Y : VExpr} (hTj : Tj.type = .foralls ps' Y)
    (hps'l : ps'.length = d.params.length) {lvls : List VLevel} {args : List VExpr}
    (hlv : ∀ l ∈ lvls, l.WF d.uvars)
    (hY : VEnv.EqUpToLevels d.uvars Y ((Bt.instL lvls).subst (VExpr.Subst.dflt.consList args)))
    (hθ : VEnv.Ctx.SubstEq E d.uvars d.params.reverse (Subst.dflt.consList args)
      (Subst.dflt.consList args) (dI.params.map (·.instL lvls)).reverse)
    (hidx : Tj.indices.length = TI.indices.length) :
    d.level ≈ dI.level.inst lvls := by
  have hP : OnCtx d.params.reverse (E.IsType d.uvars) := by simpa using hPT.onCtx trivial
  -- the earlier type's body after its parameters
  have hb := hTIW.defeq
  rw [hTI, foralls_append] at hb
  have hb := (hI _).foralls_body henv (Γ := []) trivial hPI hpsD.length_eq hb
  simp only [List.append_nil] at hb
  obtain ⟨_, hb⟩ := hb.instL hlv
  simp only [List.map_reverse] at hb
  have hb := hb.substDF henv hθ.wf hP hθ
  rw [instL_foralls, subst_foralls] at hb
  simp only [VExpr.instL, VExpr.subst] at hb
  -- the auxiliary type's body after its parameters
  have ha := hTW.defeq
  rw [hTj, foralls_append] at ha
  have ha := (hI _).foralls_body henv (Γ := []) trivial hPT hps'l ha
  simp only [List.append_nil] at ha
  obtain ⟨_, ha'⟩ := ha
  have hc := VEnv.IsDefEq.eqUpToLevels henv hP ha'.hasType.1 hY
  have h := (hI _).trans hP ((hI _).trans hP ⟨_, hb.symm⟩ ⟨_, hc.symm⟩) ⟨_, ha'⟩
  have hT := hTW.indices
  have h := (hI _).foralls_body henv hP hT (by simp [hidx]) h
  exact Setoid.symm ((hI _).sort_equiv henv hsu (hT.onCtx hP) h)

/-- An auxiliary type's constructor's fields are the earlier constructor's, at the occurrence's
levels and arguments: entrywise, definitionally, under the earlier fields. -/
theorem VInductDecl.auxFields {E envT envTI : VEnv} {d dI : VInductDecl}
    (hI : E.TypingInv d.uvars) (henv : E.Ordered) (hle : envT ≤ E) (hleI : envTI ≤ E)
    {T TI : VInductiveType} {c cI : VConstructor} {o : VNested} (hno : T.nested = some o)
    (hcW : c.WF envT d T) (hTI : TI.nested = none) (hcIW : cI.WF envTI dI TI)
    (hlv : ∀ l ∈ o.lvls, l.WF d.uvars) (hP : OnCtx d.params.reverse (E.IsType d.uvars))
    (hθ : VEnv.Ctx.SubstEq E d.uvars d.params.reverse (Subst.dflt.consList o.args)
      (Subst.dflt.consList o.args) (dI.params.map (·.instL o.lvls)).reverse)
    (hcorr : ∃ ps B, cI.type = .foralls ps B ∧ ps.length = dI.params.length ∧ ∃ ps' Y,
      ps'.length = d.params.length ∧ c.type = .foralls ps' Y ∧
      VEnv.EqUpToLevels d.uvars Y ((B.instL o.lvls).subst (VExpr.Subst.dflt.consList o.args))) :
    c.fields.length = cI.fields.length ∧
    ∀ k (h1 : k < (c.fields.map (·.type)).length)
      (h2 : k < ((cI.fields.map (·.type)).map (VExpr.instL o.lvls)).length),
      ∃ u, E.IsDefEq d.uvars (((c.fields.map (·.type)).take k).reverse ++ d.params.reverse)
        ((((cI.fields.map (·.type)).map (VExpr.instL o.lvls))[k]'h2).subst
          ((Subst.dflt.consList o.args).liftN k))
        ((c.fields.map (·.type))[k]'h1) (.sort u) := by
  obtain ⟨ps, Ds, hty, hps, hfs, -⟩ := hcW.shape
  obtain ⟨psI', DsI, htyI, hpsI, hfsI, -⟩ := hcIW.shape
  obtain ⟨psI, BcI, hcIty, hpsIlen, ps'', Y, hps''len, hcty, hY⟩ := hcorr
  rw [hcIty, foralls_append] at htyI
  obtain ⟨rfl, hB⟩ := VExpr.foralls_inj htyI (by rw [hpsIlen, hpsI.length_eq])
  rw [hty, foralls_append] at hcty
  obtain ⟨rfl, rfl⟩ := VExpr.foralls_inj hcty (by rw [hps''len, hps.length_eq])
  rw [hB, instL_foralls, subst_foralls, VInductiveType.typeApp_of_none hTI] at hY
  simp only [VInductiveType.typeApp, hno, instL_appN, instL, subst_appN, List.map_append] at hY
  obtain ⟨hlen1, hZ, -⟩ := VEnv.EqUpToLevels.foralls_inv₂ (fun _ _ => appN_const_ne_forallE)
    (fun _ _ => appN_const_ne_forallE) hY
  simp only [List.length_map, List.length_zipIdx] at hlen1
  obtain ⟨hT1, hT2⟩ := hfs.tele
  obtain ⟨hI1, hI2⟩ := hfsI.tele
  have hI1' := (hI1.mono hleI).instL hlv
  have hI2' := (hI2.mono hleI).instL' hlv
  simp only [List.map_reverse] at hI1' hI2'
  have := hI.tele_of_eqUpToLevels henv (Ds := Ds) (Vs := c.fields.map (·.type))
    (DsI := DsI.map (·.instL o.lvls)) (Ws := (cI.fields.map (·.type)).map (VExpr.instL o.lvls))
    hP hθ (hT2.mono hle) hI2' hI1' (by simpa using hlen1) (fun k h1 h2 => by
      obtain ⟨b, hb, hR⟩ := List.Forall₂.getElem?_l hZ (List.getElem?_eq_getElem h1)
      simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem
        (show k < DsI.length by simpa using h2), Option.map_some] at hb
      cases hb; simpa using hR)
  refine ⟨by rw [← hfs.length, ← hfsI.length, hlen1], fun k h1 h2 => this.2 k h1 h2⟩

namespace Labelled
variable [LModel]

/-- Field values along two field telescopes that agree through `θ` (each entry of the second,
under `θ`, is the first's), at parameters related by `θ` on the left: they are related along one
exactly when along the other. -/
theorem SubstEq.fields_iff {Δ : List VExpr} (hΔ : ⊢ Δ) :
    ∀ {P Q : List VExpr} {σ σ' τ τ' θ : Subst} {Vs Ws fs fs' : List VExpr},
      SubstEq Δ σ σ' P → SubstEq Δ τ τ' Q → (∀ i, (θ i).subst σ = τ i) →
      LModel.env.IsTele LModel.U P Vs → LModel.env.IsTele LModel.U Q Ws →
      Vs.length = Ws.length →
      (∀ k (h1 : k < Vs.length) (h2 : k < Ws.length),
        ∃ u, LModel.env.IsDefEq LModel.U ((Vs.take k).reverse ++ P) (Ws[k].subst (θ.liftN k)) Vs[k]
          (.sort u)) →
      fs.length = Vs.length → fs'.length = Vs.length →
      (SubstEq Δ (σ.consList fs) (σ'.consList fs') (Vs.reverse ++ P) ↔
        SubstEq Δ (τ.consList fs) (τ'.consList fs') (Ws.reverse ++ Q))
  | _, _, _, _, _, _, _, [], [], [], [], W, V, _, _, _, _, _, _, _ => by
    simpa [Subst.consList] using ⟨fun _ => V, fun _ => W⟩
  | P, Q, σ, σ', τ, τ', θ, Vv :: Vs, Ww :: Ws, f :: fs, f' :: fs', W, V, hθ,
      .cons ⟨u, hV⟩ hVs, .cons ⟨u', hW⟩ hWs, hl, hD, hf, hf' => by
    obtain ⟨w, hD0⟩ := hD 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, Subst.liftN, List.take_zero, List.reverse_nil,
      List.nil_append] at hD0
    -- the head types agree under the parameters
    have hθσ : (Ww.subst θ).subst σ = Ww.subst τ := by
      have : θ.comp σ = τ := funext hθ
      rw [subst_subst, this]
    have hT : Δ ⊢ Vv.subst σ ≡ Ww.subst τ : .sort w := by
      have := (hD0.symm).Lsubst' hΔ W.left; rwa [hθσ] at this
    have hcomp : ∀ i, (θ.lift i).subst (σ.cons f) = (τ.cons f) i := by
      intro i; cases i with
      | zero => rfl
      | succ i => simp only [Subst.lift, Subst.cons]; rw [lift_subst_cons]; exact hθ i
    have hlv : Vs.length = Ws.length := by simpa using hl
    have key : (Δ ⊢ f ≡ f' : Vv.subst σ) → SubstEq Δ (σ.cons f) (σ'.cons f') (Vv :: P) ∧
        SubstEq Δ (τ.cons f) (τ'.cons f') (Ww :: Q) := fun h =>
      ⟨.cons (by simpa [Subst.tail] using W) hV (by simpa [Subst.tail] using h),
       .cons (by simpa [Subst.tail] using V) hW (by simpa [Subst.tail] using hT.defeqDF h)⟩
    have ih := fun (h : Δ ⊢ f ≡ f' : Vv.subst σ) =>
      fields_iff hΔ (Vs := Vs) (Ws := Ws) (fs := fs) (fs' := fs') (key h).1 (key h).2 hcomp hVs hWs
        (by simpa using hl) (fun k h1 h2 => by
          have := hD (k + 1) (by simp; omega) (by simp; omega)
          simpa [Subst.lift_liftN] using this) (by simpa using hf) (by simpa using hf')
    simp only [Subst.consList, List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · intro H
      have H0 := VEnv.Ctx.SubstEq.dropList (as := fs) (as' := fs') (Bs := Vs) (by simpa using hf)
        (by simpa using hf') H
      cases H0 with | cons _ _ hh => exact (ih (by simpa [Subst.tail] using hh)).1 H
    · intro H
      have H0 := VEnv.Ctx.SubstEq.dropList (as := fs) (as' := fs') (Bs := Ws)
        (by simpa [← hlv] using hf) (by simpa [← hlv] using hf') H
      cases H0 with | cons _ _ hh =>
      exact (ih (hT.symm.defeqDF (by simpa [Subst.tail] using hh))).2 H

/-- **Label transport for an auxiliary constructor**: its labels at the earlier constructor, at
the occurrence's levels and parameters, are related exactly when its own fields are related along
its own telescope. -/
theorem auxLab_iff {d dI : VInductDecl} {tI : Nat} {TI : VInductiveType} {c cI : VConstructor}
    {n : VNested} (hcs : CtorSpec c.name dI tI TI cI)
    (hθ : VEnv.Ctx.SubstEq LModel.env d.uvars d.params.reverse (Subst.dflt.consList n.args)
      (Subst.dflt.consList n.args) (dI.params.map (·.instL n.lvls)).reverse)
    (hcT : LModel.env.IsTele d.uvars d.params.reverse (c.fields.map (·.type)))
    (hlenF : c.fields.length = cI.fields.length) (hlvlen : n.lvls.length = dI.uvars)
    (hargslen : n.args.length = dI.params.length)
    (hF : ∀ k (h1 : k < (c.fields.map (·.type)).length)
      (h2 : k < ((cI.fields.map (·.type)).map (VExpr.instL n.lvls)).length),
      ∃ u, LModel.env.IsDefEq d.uvars (((c.fields.map (·.type)).take k).reverse ++ d.params.reverse)
        ((((cI.fields.map (·.type)).map (VExpr.instL n.lvls))[k]'h2).subst
          ((Subst.dflt.consList n.args).liftN k))
        ((c.fields.map (·.type))[k]'h1) (.sort u))
    {L : List VLevel} (hL : ∀ l ∈ L, l.WF LModel.U) {Δ : List VExpr} (hΔ : ⊢ Δ)
    {ps ps' fs fs' : List VExpr}
    (Wp : SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps')
      (d.params.map (·.instL L)).reverse) :
    CtorLabelEq Δ c.name (n.lvls.map (·.inst L))
        (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps)) fs c.name
        (n.lvls.map (·.inst L)) (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps'))
        fs' ↔
      fs.length = c.fields.length ∧ fs'.length = c.fields.length ∧
        SubstEq Δ (Subst.dflt.consList (ps ++ fs)) (Subst.dflt.consList (ps' ++ fs'))
          (ctorTele d c L) := by
  have hH : ∀ l ∈ n.lvls.map (·.inst L), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hL
  have hθL : SubstEq (d.params.map (·.instL L)).reverse
      (Subst.dflt.consList (n.args.map (·.instL L))) (Subst.dflt.consList (n.args.map (·.instL L)))
      (dI.params.map (·.instL (n.lvls.map (·.inst L)))).reverse := by
    have := hθ.instL hL
    simpa [VExpr.Subst.instL_consList_dflt, List.map_reverse, instL_instL, Function.comp_def] using this
  have hτ : ∀ qs : List VExpr, (Subst.dflt.consList (n.args.map (·.instL L))).comp
      (Subst.dflt.consList qs) =
      Subst.dflt.consList (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList qs)) := by
    intro qs; rw [VExpr.Subst.dflt_consList_comp, List.map_map]; rfl
  have V : SubstEq Δ (Subst.dflt.consList (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps)))
      (Subst.dflt.consList (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps')))
      (dI.params.map (·.instL (n.lvls.map (·.inst L)))).reverse := by
    have := VEnv.Ctx.SubstEq.comp henv hΔ Wp hθL
    rwa [hτ, hτ] at this
  have hVs : LModel.env.IsTele LModel.U (d.params.map (·.instL L)).reverse
      (c.fields.map (fun f : VField => f.type.instL L)) := by
    have := hcT.instL hL; simpa [List.map_reverse, Function.comp_def] using this
  have hWs : LModel.env.IsTele LModel.U (dI.params.map (·.instL (n.lvls.map (·.inst L)))).reverse
      (cI.fields.map (fun f : VField => f.type.instL (n.lvls.map (·.inst L)))) := by
    have := ((isTele_of_onCtx hcs.1.tele).append_inv.2).instL hH
    simpa [List.map_reverse, Function.comp_def] using this
  have hD : ∀ k (h1 : k < (c.fields.map (fun f : VField => f.type.instL L)).length)
      (h2 : k < (cI.fields.map (fun f : VField => f.type.instL (n.lvls.map (·.inst L)))).length),
      ∃ u, LModel.env.IsDefEq LModel.U
        (((c.fields.map (fun f : VField => f.type.instL L)).take k).reverse ++ (d.params.map (·.instL L)).reverse)
        (((cI.fields.map (fun f : VField => f.type.instL (n.lvls.map (·.inst L))))[k]'h2).subst
          ((Subst.dflt.consList (n.args.map (·.instL L))).liftN k))
        ((c.fields.map (fun f : VField => f.type.instL L))[k]'h1) (.sort u) := by
    intro k h1 h2
    obtain ⟨u, h⟩ := hF k (by simpa using h1) (by simpa using h2)
    refine ⟨u.inst L, ?_⟩
    have := h.instL hL
    rw [VExpr.instL_subst', VExpr.Subst.instL_liftN, VExpr.Subst.instL_consList_dflt] at this
    simpa [List.map_reverse, ← List.map_take, instL_instL, Function.comp_def, VExpr.instL] using this
  have hθ' : ∀ (qs : List VExpr) i, ((Subst.dflt.consList (n.args.map (·.instL L))) i).subst
      (Subst.dflt.consList qs) =
      Subst.dflt.consList (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList qs)) i :=
    fun qs i => congrFun (hτ qs) i
  have hiff := fun (hf : fs.length = c.fields.length) (hf' : fs'.length = c.fields.length) =>
    SubstEq.fields_iff hΔ (fs := fs) (fs' := fs') Wp V (hθ' ps) hVs hWs (by simp [hlenF]) hD
      (by simpa using hf) (by simpa using hf')
  have eT : ctorTele d c L = (c.fields.map (fun f : VField => f.type.instL L)).reverse ++
      (d.params.map (·.instL L)).reverse := by
    simp [ctorTele_eq, List.map_reverse]
  have eTI : ctorTele dI cI (n.lvls.map (·.inst L)) =
      (cI.fields.map (fun f : VField => f.type.instL (n.lvls.map (·.inst L)))).reverse ++
      (dI.params.map (·.instL (n.lvls.map (·.inst L)))).reverse := by
    simp [ctorTele_eq, List.map_reverse]
  constructor
  · rintro ⟨-, -, d', t', T', c', hcs', -, -, -, -, -, hf, hf', W⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
    rw [← hlenF] at hf hf'
    refine ⟨hf, hf', ?_⟩
    rw [eT, Subst.consList_append, Subst.consList_append]
    rw [eTI, Subst.consList_append, Subst.consList_append] at W
    exact (hiff hf hf').2 W
  · rintro ⟨hf, hf', W⟩
    rw [eT, Subst.consList_append, Subst.consList_append] at W
    have W' := (hiff hf hf').1 W
    refine ⟨rfl, forall₂_equiv_refl _, dI, tI, TI, cI, hcs, hH, hH,
      by simp [hlvlen], by simp [hargslen], by simp [hargslen], by rw [hf, hlenF],
      by rw [hf', hlenF], ?_⟩
    rw [eTI, Subst.consList_append, Subst.consList_append]
    exact W'

/-- The head's labels at equivalent levels, for an auxiliary constructor. -/
theorem auxLab_relevel {d dI : VInductDecl} {tI : Nat} {TI : VInductiveType} {c cI : VConstructor}
    {n : VNested} (hcs : CtorSpec c.name dI tI TI cI)
    (hθ : VEnv.Ctx.SubstEq LModel.env d.uvars d.params.reverse (Subst.dflt.consList n.args)
      (Subst.dflt.consList n.args) (dI.params.map (·.instL n.lvls)).reverse)
    (hP : OnCtx d.params.reverse (LModel.env.IsType d.uvars))
    {L L' : List VLevel} (hL : ∀ l ∈ L, l.WF LModel.U) (hL' : ∀ l ∈ L', l.WF LModel.U)
    (heq : List.Forall₂ (· ≈ ·) L L') {Δ : List VExpr} (hΔ : ⊢ Δ)
    {cn ls₀ ps₀ fs₀ ps fs}
    (Wp : SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps)
      (d.params.map (·.instL L)).reverse)
    (h : CtorLabelEq Δ cn ls₀ ps₀ fs₀ c.name (n.lvls.map (·.inst L))
      (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps)) fs) :
    CtorLabelEq Δ cn ls₀ ps₀ fs₀ c.name (n.lvls.map (·.inst L'))
      (n.args.map fun a => (a.instL L').subst (Subst.dflt.consList ps)) fs := by
  have hH : ∀ l ∈ n.lvls.map (·.inst L), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hL
  have hH' : ∀ l ∈ n.lvls.map (·.inst L'), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hL'
  have heqH : List.Forall₂ (· ≈ ·) (n.lvls.map (·.inst L)) (n.lvls.map (·.inst L')) := by
    refine List.forall₂_map_left_iff.2 <| List.forall₂_map_right_iff.2 <|
      Lean4Lean.List.Forall₂.rfl fun _ _ => VLevel.inst_congr (by rfl) heq
  obtain ⟨rfl, hl0, d', t', T', c', hcs', hls₀, -, hlen0, hp0, hpL, hf0, hf, W⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
  -- the occurrence's parameters at the two levels
  have hτ : ∀ (L₁ : List VLevel) (qs : List VExpr),
      (Subst.dflt.consList (n.args.map (·.instL L₁))).comp (Subst.dflt.consList qs) =
      Subst.dflt.consList (n.args.map fun a => (a.instL L₁).subst (Subst.dflt.consList qs)) := by
    intro L₁ qs; rw [VExpr.Subst.dflt_consList_comp, List.map_map]; rfl
  have hθLL : SubstEq (d.params.map (·.instL L)).reverse
      (Subst.dflt.consList (n.args.map (·.instL L))) (Subst.dflt.consList (n.args.map (·.instL L')))
      (dI.params.map (·.instL (n.lvls.map (·.inst L)))).reverse := by
    have := hθ.instL_r henv hL hL' heq hP
    simpa [VExpr.Subst.instL_consList_dflt, List.map_reverse, instL_instL, Function.comp_def]
      using this
  have M2 : SubstEq Δ (Subst.dflt.consList (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps)))
      (Subst.dflt.consList (n.args.map fun a => (a.instL L').subst (Subst.dflt.consList ps)))
      (dI.params.map (·.instL ls₀)).reverse := by
    have := VEnv.Ctx.SubstEq.comp henv hΔ Wp hθLL
    rw [hτ, hτ] at this
    have hPI : OnCtx dI.params.reverse (LModel.env.IsType dI.uvars) :=
      onCtx_append_right (A := (cI.fields.map (·.type)).reverse) (by simpa using hcs.1.tele)
    have := SubstEq.instL_congr hΔ hH hls₀ (forall₂_equiv_symm hl0) hPI
      (by simpa [List.map_reverse] using this)
    simpa [List.map_reverse] using this
  have M1 := (W.symm hΔ).trans hΔ W
  have eTI : ctorTele dI cI ls₀ = (cI.fields.map (fun f : VField => f.type.instL ls₀)).reverse ++
      (dI.params.map (·.instL ls₀)).reverse := by
    simp [ctorTele_eq, List.map_reverse]
  rw [eTI] at M1 W
  simp only [Subst.consList_append] at M1 W
  have hlA : (n.args.map fun a => (a.instL L).subst (Subst.dflt.consList ps)).length =
      (dI.params.map (·.instL ls₀)).length := by simpa using hpL
  have hlA' : (n.args.map fun a => (a.instL L').subst (Subst.dflt.consList ps)).length =
      (dI.params.map (·.instL ls₀)).length := by simpa using hpL
  have M1p := VEnv.Ctx.SubstEq.dropList (by simpa using hf) (by simpa using hf) M1
  have hWs : LModel.env.IsTele LModel.U (dI.params.map (·.instL ls₀)).reverse
      (cI.fields.map (fun f : VField => f.type.instL ls₀)) := by
    have := ((isTele_of_onCtx hcs.1.tele).append_inv.2).instL hls₀
    simpa [List.map_reverse, Function.comp_def] using this
  have hD : ∀ k (h1 : k < (cI.fields.map (fun f : VField => f.type.instL ls₀)).length)
      (h2 : k < (cI.fields.map (fun f : VField => f.type.instL ls₀)).length),
      ∃ u, LModel.env.IsDefEq LModel.U
        (((cI.fields.map (fun f : VField => f.type.instL ls₀)).take k).reverse ++
          (dI.params.map (·.instL ls₀)).reverse)
        (((cI.fields.map (fun f : VField => f.type.instL ls₀))[k]'h2).subst (Subst.id.liftN k))
        ((cI.fields.map (fun f : VField => f.type.instL ls₀))[k]'h1) (.sort u) := by
    intro k h1 h2
    have e : ∀ k, Subst.id.liftN k = Subst.id := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [Subst.liftN, ih]
    rw [e, subst_id]
    have hWs' := hWs
    rw [← List.take_append_drop k (cI.fields.map (fun f : VField => f.type.instL ls₀))] at hWs'
    have := hWs'.append_inv.2
    rw [List.drop_eq_getElem_cons h1] at this
    cases this with | cons hA _ => obtain ⟨u, hu⟩ := hA; exact ⟨u, hu⟩
  have hiff := SubstEq.fields_iff hΔ (θ := .id) (fs := fs) (fs' := fs) M1p M2 (fun _ => rfl) hWs hWs
    rfl hD (by simpa using hf) (by simpa using hf)
  have W' := (hiff.1 M1)
  have W2 := W.trans hΔ W'
  rw [← Subst.consList_append, ← Subst.consList_append, ← eTI] at W2
  refine CtorLabelEq.relevel_r ⟨rfl, hl0, dI, tI, TI, cI, hcs, hls₀, hH, hlen0, hp0,
    by simpa using hpL, hf0, hf, W2⟩ hH' heqH

end Labelled

namespace VEnv

/-- Uniqueness of sorts in `E`. -/
def SortUniq (E : VEnv) (U : Nat) : Prop :=
  ∀ {Γ X u v}, OnCtx Γ (E.IsType U) → E.HasType U Γ X (.sort u) → E.HasType U Γ X (.sort v) →
    u ≈ v

end VEnv

namespace Labelled
variable [LModel]

/-- **`RecSpecA0` at an auxiliary type's recursor, from an environment `E` with the block's
types, constructors and recursors**, in which typing is unique, Π-injective and unique at sorts:
the block's types and the earlier blocks' constructors are read in the environment before the
block, `env₀`, and `E`'s judgments move to the model's environment. -/
theorem RecSpecA0.of_env {E env₀ envT : VEnv} (hE : E.Ordered) (hI : ∀ U, E.TypingInv U)
    (hsu : ∀ U, VEnv.SortUniq E U) (hle : E ≤ LModel.env) {d : VInductDecl} {j : Nat}
    {Tj : VInductiveType} (henv₀ : env₀.WF) (hdW : d.WF env₀)
    (hT : env₀.addConstList d.typeConsts = some envT) (hleT : envT ≤ E)
    (hc : E.constants (d.recName j) = some ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j Tj⟩)
    (hdf : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).WF E)
    (hiota : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
      LModel.env.defeqs (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c))
    (hblk : ∃ s t, LModel.env.inducts s = some (d, t))
    (hnotCtor : ∀ {d' t' T' c'}, ¬CtorSpec0 (d.recName j) d' t' T' c')
    (hnotOwn : ∀ {d' j' Tj'}, ¬RecSpec0 (d.recName j) d' j' Tj')
    (hnodup : ∀ T ∈ d.allTypes, (T.ctors.map (·.name)).Nodup)
    (hcspec : ∀ {s d' t T c}, env₀.inducts s = some (d', t) → d'.types[t]? = some T →
      c ∈ T.ctors → CtorSpec c.name d' t T c)
    (hcdef : ∀ {s d' t T c}, env₀.inducts s = some (d', t) → d'.types[t]? = some T →
      c ∈ T.ctors → E.IsDefEqU d'.uvars [] c.type
        (.foralls (d'.params ++ c.fields.map (·.type))
          (.appN (.const T.name (VLevel.params d'.uvars))
            (VExpr.bvars d'.params.length c.fields.length ++ c.indices))))
    (hlarge : d.LargeElim) (hj : d.allTypes[j]? = some Tj) (hjt : d.types.length ≤ j) :
    RecSpecA0 (d.recName j) d j Tj ∧
    ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
      ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
      OnCtx ((iotaCtx d c).map (·.instL ls)).reverse (E.IsType LModel.U) ∧
      ∃ dH tH TH cH, CtorSpec c.name dH tH TH cH ∧ env₀.inducts TH.name = some (dH, tH) ∧
        OnCtx (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) (E.IsType LModel.U) ∧
        (iotaHeadArgs d Tj c ls).length =
          (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length ∧
        VEnv.Ctx.SubstEq E LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
          (Subst.dflt.consList (iotaHeadArgs d Tj c ls))
          (Subst.dflt.consList (iotaHeadArgs d Tj c ls))
          (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) := by
  have hle0 : env₀ ≤ E := (VEnv.addConstList_le hT).trans hleT
  have hTall : Tj ∈ d.allTypes := List.mem_of_getElem? hj
  have hTaux : Tj ∈ d.aux := by
    rw [VInductDecl.allTypes, List.getElem?_append_right hjt] at hj
    exact List.mem_of_getElem? hj
  obtain ⟨n, hn, hAux⟩ := hdW.aux Tj hTaux
  have hAuxW := hAux envT hT
  obtain ⟨hTW, hcsW⟩ := hdW.ctors envT hT Tj hTall
  have hTW := hTW.mono hleT
  have hPT : E.IsTele d.uvars [] d.params := hdW.params.mono hle0
  have hPP : OnCtx d.params.reverse (E.IsType d.uvars) := by simpa using hPT.onCtx trivial
  -- the earlier type the auxiliary type stands for
  obtain ⟨⟨dI, tI, TI, hindE, hTI, hlvlen, hlvwf, hargslen, hargs, hty, hctors⟩⟩ := hAuxW
  have hind0 : env₀.inducts n.ind = some (dI, tI) := by rwa [VEnv.addConstList_inducts hT] at hindE
  have hargs := fun i a P h1 h2 => (hargs i a P h1 h2).mono hleT
  obtain ⟨envI₀, envTI, -, hdIW, hTIc, hleTI0, TI', hTI', hTIn⟩ := henv₀.inducts hind0
  have hleTI : envTI ≤ E := hleTI0.trans hle0
  cases (List.getOpt_eq_getElem? .. ▸ hTI).symm.trans hTI'
  have hleI0 : envI₀ ≤ E := (VEnv.addConstList_le hTIc).trans hleTI
  have hTImem : TI ∈ dI.types := List.mem_of_getOpt hTI
  have hTInone : TI.nested = none := (hdIW.types TI hTImem).2
  obtain ⟨hTIW, hcIsW⟩ := hdIW.ctors envTI hTIc TI (List.mem_append_left _ hTImem)
  have hTIW := hTIW.mono hleTI
  have hPI : E.IsTele dI.uvars [] dI.params := hdIW.params.mono hleI0
  have hname : n.ind = TI.name := hTIn.symm
  have hθ : VEnv.Ctx.SubstEq E d.uvars d.params.reverse (Subst.dflt.consList n.args)
      (Subst.dflt.consList n.args) (dI.params.map (·.instL n.lvls)).reverse := by
    have := VEnv.Ctx.SubstEq.ofGetElem (σ := Subst.dflt) (Γ := d.params.reverse) (Δ := [])
      .nil n.args.length (As := dI.params.map (·.instL n.lvls)) rfl
      (by simpa using hPI.instL hlvwf (Γ := [])) (by simp [hargslen]) (fun r h h' => by
        have hr' : r < dI.params.length := by simpa using h'
        have := hargs r _ _ (by rw [List.getOpt_eq_getElem?]; exact List.getElem?_eq_getElem h)
          (by rw [List.getOpt_eq_getElem?]; exact List.getElem?_eq_getElem hr')
        simpa using this)
    simpa using this
  have hargsC : ∀ a ∈ n.args, a.ClosedN d.params.length := by
    intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    have hi' : i < dI.params.length := hargslen ▸ (List.getElem?_eq_some_iff.1 hi).1
    have := hargs i a _ (by rwa [List.getOpt_eq_getElem?])
      (by rw [List.getOpt_eq_getElem?]; exact List.getElem?_eq_getElem hi')
    simpa using this.closedN hE (VEnv.CtxWF.closed hE hPP)
  -- each constructor: the earlier constructor, and their fields' agreement
  have hdat : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
      ∃ cI : VConstructor, cI ∈ TI.ctors ∧
      CtorSpec c.name dI tI TI cI ∧ c.fields.length = cI.fields.length ∧
      E.IsTele d.uvars d.params.reverse (c.fields.map (·.type)) ∧
      Tj.indices.length = TI.indices.length ∧
      ∀ k (h1 : k < (c.fields.map (·.type)).length)
        (h2 : k < ((cI.fields.map (·.type)).map (VExpr.instL n.lvls)).length),
        ∃ u, E.IsDefEq d.uvars (((c.fields.map (·.type)).take k).reverse ++ d.params.reverse)
          ((((cI.fields.map (·.type)).map (VExpr.instL n.lvls))[k]'h2).subst
            ((Subst.dflt.consList n.args).liftN k))
          ((c.fields.map (·.type))[k]'h1) (.sort u) := by
    intro q c hq'
    have hcm : c ∈ Tj.ctors := by
      obtain ⟨T, hT', hcm⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq')
      cases hj.symm.trans hT'; exact hcm
    obtain ⟨cI, hcI, hcn, hcorr⟩ := Lean4Lean.List.Forall₂.forall_exists_r hctors c hcm
    have hcs := hcspec hind0 (List.getOpt_eq_getElem? .. ▸ hTI) hcI
    rw [← hcn] at hcs
    have hcW := (hcsW c hcm).mono hleT
    have hcIW := (hcIsW cI hcI).mono hleTI
    have hF := VInductDecl.auxFields (hI d.uvars) hE .rfl .rfl hn hcW hTInone hcIW hlvwf hPP hθ
      hcorr
    obtain ⟨-, hcnt⟩ := VInductDecl.auxCounts hn hcW hTInone hcIW hargslen hcorr
    obtain ⟨_, Ds, -, -, hfs, -⟩ := hcW.shape
    refine ⟨cI, hcI, hcs, hF.1, hfs.tele.1, ?_, hF.2⟩
    rw [← hcW.indices.1, hcnt, hcIW.indices.1]
  have hrelL : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) →
      (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true := by
    intro ls hls
    rcases hdW.largeElim hlarge with hnz | ⟨T, -, haux, -⟩
    · exact hnz.rel_inst _
    · rw [haux] at hTaux; cases hTaux
  have hlsR : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) →
      ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro ls hls l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  -- the recursor's type is its telescope
  obtain ⟨u0, hRty0, -⟩ := hE.isType.1 hc
  have hRty : E.IsType d.recUVars [] (.foralls (recArgTys0 d j Tj) (recCod d j Tj)) := by
    rw [← recType_eq]; exact ⟨_, hRty0⟩
  obtain ⟨htele, hcod⟩ := VEnv.IsType.foralls_inv hE hRty
  have hrule {q c} (hq : d.allCtors[q]? = some (j, c)) :
      OnCtx (iotaCtx d c).reverse (E.IsType d.recUVars) ∧
      (iotaBody d q c).WF E d.recUVars (iotaCtx d c).reverse := by
    obtain ⟨hl, hr⟩ := hdf hq
    have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
        d.recUVars := by simp [VInductDecl.iotaRule]
    rw [hu] at hl hr
    rw [iotaRule_rhs] at hr
    obtain ⟨h1, -⟩ := VExpr.WF.lams_inv hE (Γ := []) (As := iotaCtx d c)
      (e := VExpr.appN (d.recConst (VLevel.params d.recUVars) j) _) trivial ⟨_, hl⟩
    obtain ⟨-, h3⟩ := VExpr.WF.lams_inv hE (Γ := []) trivial ⟨_, hr⟩
    have h1 := h1.onCtx (Γ := []) trivial
    simp only [List.append_nil] at h1 h3
    exact ⟨h1, h3⟩
  -- the iota rule's left side under its binders, at levels
  have hlhs {q : Nat} {c : VConstructor} {ls : List VLevel} (hq : d.allCtors[q]? = some (j, c)) (hls : ∀ l ∈ ls, l.WF LModel.U)
      (hlen : ls.length = d.recUVars) :
      OnCtx ((iotaCtx d c).map (·.instL ls)).reverse (E.IsType LModel.U) ∧
      (VExpr.appN (.const (d.recName j) ls) (iotaArgsA d Tj c ls)).WF E LModel.U
        ((iotaCtx d c).map (·.instL ls)).reverse := by
    obtain ⟨hl, -⟩ := hdf hq
    have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
        d.recUVars := by simp [VInductDecl.iotaRule]
    rw [hu] at hl
    obtain ⟨eL, -, -⟩ := iotaRuleA_instL (c := c) (q := q) hj hn hlen
    have hL := hl.instL hls
    rw [eL] at hL
    obtain ⟨hΓ0, hLb⟩ := VExpr.WF.lams_inv hE (Γ := []) trivial ⟨_, hL⟩
    have hΓ := hΓ0.onCtx (Γ := []) trivial
    simp only [List.append_nil] at hΓ hLb
    exact ⟨by simpa [List.map_reverse] using hΓ, by simpa [List.map_reverse] using hLb⟩
  -- the head's arguments, in `E`
  have hheadE : ∀ {q : Nat} {c : VConstructor}, d.allCtors[q]? = some (j, c) →
      ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.recUVars →
      OnCtx ((iotaCtx d c).map (·.instL ls)).reverse (E.IsType LModel.U) ∧
      ∃ dH tH TH cH, CtorSpec c.name dH tH TH cH ∧ env₀.inducts TH.name = some (dH, tH) ∧
        OnCtx (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) (E.IsType LModel.U) ∧
        (iotaHeadArgs d Tj c ls).length =
          (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length ∧
        VEnv.Ctx.SubstEq E LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
          (Subst.dflt.consList (iotaHeadArgs d Tj c ls))
          (Subst.dflt.consList (iotaHeadArgs d Tj c ls))
          (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) := by
    intro q c hq' ls hls hlen
    obtain ⟨cI, hcI, hcs, hlenF, -, -, -⟩ := hdat hq'
    have hcIc : E.constants c.name = some ⟨dI.uvars, cI.type⟩ := by
      have hm : (tI, cI) ∈ dI.ctors := VInductDecl.mem_ctors_iff.2 ⟨_, List.getOpt_eq_getElem? .. ▸ hTI, hcI⟩
      have := hle0.constants (henv₀.ctor_constant hind0 hm)
      rwa [hcs.1.name] at this
    have hcId := hcdef hind0 (List.getOpt_eq_getElem? .. ▸ hTI) hcI
    have hlsH : ∀ l ∈ headLvls Tj (d.recLevels.map (·.inst ls)), l.WF LModel.U := by
      intro l hl
      simp only [headLvls, hn, List.mem_map] at hl
      obtain ⟨l₀, -, rfl⟩ := hl; exact VLevel.WF.inst (hlsR hls)
    have hlenH : (headLvls Tj (d.recLevels.map (·.inst ls))).length = dI.uvars := by
      simp [headLvls, hn, hlvlen]
    obtain ⟨hΓ, hLb⟩ := hlhs hq' hls hlen
    rw [iotaArgsA_eq, appN_append_singleton] at hLb
    have hmaj := (VExpr.WF.app_inv₂ hE hΓ hLb).2
    have hlA : (iotaHeadArgs d Tj c ls).length =
        (dI.params ++ cI.fields.map (·.type)).length := by
      simp [iotaHeadArgs, headPs, hn, hargslen, hlenF]
    have W := (hI LModel.U).args_of_const hE hΓ hcIc hlsH hlenH hcId hmaj hlA
    have hcIW := (hcIsW cI hcI).mono hleTI
    obtain ⟨_, DsI, -, -, hfsI, -⟩ := hcIW.shape
    have hTt : E.IsTele dI.uvars [] (dI.params ++ cI.fields.map (·.type)) :=
      hPI.append (by simpa using hfsI.tele.1)
    have hTt' := (hTt.instL hlsH).onCtx (Γ := []) trivial
    refine ⟨hΓ, dI, tI, TI, cI, hcs, hname ▸ hind0, ?_, by simpa [ctorArgTys] using hlA, ?_⟩
    · simpa [ctorTele_eq, List.map_reverse] using hTt'
    · simpa [ctorTele, ctorArgTys, List.map_reverse] using W
  refine ⟨?_, hheadE⟩
  refine ⟨hblk, hj, hjt, hlarge, rfl, hnotCtor, hnotOwn, hle.constants hc,
    ?tele, ?cod, hrelL, ?nodup, hiota,
    (fun hq => (hrule hq).1.mono fun h => h.mono hle),
    (fun hq => let ⟨B, h⟩ := (hrule hq).2; ⟨B, h.mono hle⟩),
    ?lab, ?args, ?head, ?indLen, ?idxTele, ?bodyTy, ?labRel⟩
  case tele =>
    have := (htele.mono hle).onCtx (Γ := []) trivial
    simpa using this
  case cod =>
    obtain ⟨u, h⟩ := hcod
    exact ⟨u, by simpa using h.mono hle⟩
  case nodup =>
    intro q q' c c' h1 h2 hnm
    obtain rfl := VEnv.allCtors_pos' hnodup h1 h2 hnm
    rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  case lab =>
    intro q c hq ls hls Δ hΔ ps ps' fs fs' _ _ Wp
    obtain ⟨cI, -, hcs, hlenF, hcT, -, hF⟩ := hdat hq
    simp only [headLvls, headPs, hn]
    exact auxLab_iff hcs (hθ.mono hle) (hcT.mono hle) hlenF hlvlen hargslen
      (fun k h1 h2 => let ⟨u, h⟩ := hF k h1 h2; ⟨u, h.mono hle⟩) (hlsR hls) hΔ Wp
  case labRel =>
    intro q c hq ls ls' hls hls' heq Δ hΔ cn ls₀ ps₀ fs₀ ps fs _ Wp h
    obtain ⟨cI, -, hcs, -, -, -, -⟩ := hdat hq
    simp only [headLvls, headPs, hn] at h ⊢
    have heqL : List.Forall₂ (· ≈ ·) (d.recLevels.map (·.inst ls)) (d.recLevels.map (·.inst ls')) :=
      List.forall₂_map_left_iff.2 <| List.forall₂_map_right_iff.2 <|
        Lean4Lean.List.Forall₂.rfl fun _ _ => VLevel.inst_congr (by rfl) heq
    exact auxLab_relevel hcs (hθ.mono hle) (hPP.mono fun h => h.mono hle) (hlsR hls) (hlsR hls')
      heqL hΔ Wp h
  case head =>
    intro q c hq'
    obtain ⟨cI, hcI, hcs, hlenF, -, hidx, -⟩ := hdat hq'
    have hcIc : E.constants c.name = some ⟨dI.uvars, cI.type⟩ := by
      have hm : (tI, cI) ∈ dI.ctors := VInductDecl.mem_ctors_iff.2 ⟨_, List.getOpt_eq_getElem? .. ▸ hTI, hcI⟩
      have := hle0.constants (henv₀.ctor_constant hind0 hm)
      rwa [hcs.1.name] at this
    have hcId := hcdef hind0 (List.getOpt_eq_getElem? .. ▸ hTI) hcI
    have hTIc' : E.constants TI.name = some ⟨dI.uvars, TI.type⟩ := by
      have := (henv₀.type_constant hind0 (List.getOpt_eq_getElem? .. ▸ hTI))
      rw [← this.1] at this; exact hle0.constants this.2
    refine ⟨dI, tI, TI, cI, hcs, fun {ls} hls hlen => ?_⟩
    have hlsH : ∀ l ∈ headLvls Tj (d.recLevels.map (·.inst ls)), l.WF LModel.U := by
      intro l hl
      simp only [headLvls, hn, List.mem_map] at hl
      obtain ⟨l₀, -, rfl⟩ := hl; exact VLevel.WF.inst (hlsR hls)
    have hlenH : (headLvls Tj (d.recLevels.map (·.inst ls))).length = dI.uvars := by
      simp [headLvls, hn, hlvlen]
    have hrel : dI.level.inst (headLvls Tj (d.recLevels.map (·.inst ls))) ≈
        d.level.inst (d.recLevels.map (·.inst ls)) := by
      obtain ⟨ps, Bt, hTIty, hpsD, ps', Y, hps'D, hTjty, hY⟩ := hty
      have hlev := VInductDecl.aux_level_equiv hI hE (hsu d.uvars) hTW hTIW hPT hPI hTIty
        (hpsD.mono hleT) hTjty
        hps'D.length_eq hlvwf hY hθ hidx
      have e : d.level.inst (d.recLevels.map (·.inst ls)) ≈
          dI.level.inst (headLvls Tj (d.recLevels.map (·.inst ls))) := by
        simp only [headLvls, hn]
        have := VLevel.inst_congr_l (ls := d.recLevels.map (·.inst ls)) hlev
        rwa [VLevel.inst_inst] at this
      exact Setoid.symm e
    refine ⟨hlsH, hlenH, hrel, by simp [headPs, hn, hargslen], ?_, ⟨n, hn, hname, hargsC⟩, ?_⟩
    · obtain ⟨hΓ, hLb⟩ := hlhs hq' hls hlen
      rw [iotaArgsA_eq, appN_append_singleton] at hLb
      have hmaj := (VExpr.WF.app_inv₂ hE hΓ hLb).2
      have hlA : (iotaHeadArgs d Tj c ls).length =
          (dI.params ++ cI.fields.map (·.type)).length := by
        simp [iotaHeadArgs, headPs, hn, hargslen, hlenF]
      have W := (hI LModel.U).args_of_const hE hΓ hcIc hlsH hlenH hcId hmaj hlA
      exact ⟨by simpa [ctorArgTys] using hlA, by simpa [ctorArgTys] using hlA,
        by simpa [ctorArgTys, List.map_reverse] using W.mono hle⟩
    · -- the major premise's type: the earlier type former, at the occurrence
      have htl : OnCtx (recArgTys d j Tj ls).reverse (E.IsType LModel.U) := by
        have := (htele.instL hls).onCtx (Γ := []) trivial
        simpa [recArgTys, List.map_reverse] using this
      have hk : recNB d + Tj.indices.length < (recArgTys d j Tj ls).length := by
        rw [length_recArgTys]; omega
      have hsplit := (List.take_append_drop (recNB d + Tj.indices.length) (recArgTys d j Tj ls)).symm
      rw [List.drop_eq_getElem_cons hk] at hsplit
      have htl' := htl
      rw [hsplit] at htl'
      obtain ⟨u, hEty⟩ := (onCtx_append_right (by
        simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
          List.singleton_append] using htl' :
        OnCtx (((recArgTys d j Tj ls).drop (recNB d + Tj.indices.length + 1)).reverse ++
          (recArgTys d j Tj ls)[recNB d + Tj.indices.length] ::
          ((recArgTys d j Tj ls).take (recNB d + Tj.indices.length)).reverse)
          (E.IsType LModel.U))).2
      have hΓ : OnCtx (teleCtx (recArgTys d j Tj ls) (recNB d + Tj.indices.length))
          (E.IsType LModel.U) := by
        have : OnCtx (((recArgTys d j Tj ls).drop (recNB d + Tj.indices.length + 1)).reverse ++
            (recArgTys d j Tj ls)[recNB d + Tj.indices.length] ::
            teleCtx (recArgTys d j Tj ls) (recNB d + Tj.indices.length)) (E.IsType LModel.U) := by
          simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
            List.singleton_append, teleCtx] using htl'
        exact (onCtx_append_right this).1
      have hEm := recArgTys_teleEntry_majorA (d := d) (j := j) (ls := ls) hn hname
      rw [majTA, lift'_consN_skipN, liftN_appN, List.map_append, headPs_liftN,
        bvars_liftN_hi _ _ _ _ (Nat.le_refl _), bvars_liftN_lo _ _ _ (Nat.le_refl _)] at hEm
      simp only [VExpr.liftN] at hEm
      rw [show Tj.indices.length + (d.allTypes.length + d.allCtors.length) =
        d.allTypes.length + d.allCtors.length + Tj.indices.length by omega] at hEm
      rw [teleEntry_eq hk] at hEm
      rw [hEm] at hEty
      have hl : (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
          (d.allTypes.length + d.allCtors.length + Tj.indices.length)) ++
          bvars Tj.indices.length 0).length = (dI.params ++ TI.indices).length := by
        simp [headPs, hn, hargslen, hidx]
      have W := (hI LModel.U).args_of_const hE hΓ hTIc' hlsH hlenH hTIW.defeq
        ⟨_, hEty⟩ hl
      refine ⟨⟨by simpa [indArgTys] using hl, by simpa [indArgTys] using hl,
        by simpa [indArgTys, List.map_reverse] using W.mono hle⟩, ?_⟩
      -- the occurrence's parameters, over the block's
      intro a ha
      simp only [headPs, hn, List.mem_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      obtain ⟨j₀, hj₀, rfl⟩ := List.getElem_of_mem ha₀
      have hi : n.args.length - 1 - j₀ < (dI.params.map (·.instL n.lvls)).reverse.length := by
        simp [← hargslen]; omega
      obtain ⟨A, hlk⟩ := Lookup.exists_of_lt hi
      have H := hθ.lookup hlk
      rw [Subst.consList_lt _ _ _ (by omega), List.getElem_reverse] at H
      have e : n.args.length - 1 - (n.args.length - 1 - j₀) = j₀ := by omega
      simp only [e] at H
      have hcl := (hargsC _ ha₀).instL (ls := d.recLevels.map (·.inst ls))
      have e2 : (n.args[j₀].instL (d.recLevels.map (·.inst ls))).subst
          (Subst.dflt.consList (bvars d.params.length 0)) =
          n.args[j₀].instL (d.recLevels.map (·.inst ls)) := by
        rw [hcl.subst_congr (σ' := Subst.id) fun i hi => by
          simp [Subst.consList_bvars, hi, Subst.id]]
        exact VExpr.subst_id
      rw [e2]
      have H' := (H.hasType.1.instL (hlsR hls)).mono hle
      rw [List.map_reverse] at H'
      exact ⟨_, H'⟩
  case indLen =>
    intro q c hq
    obtain ⟨T, hT', hcm⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq)
    cases hj.symm.trans hT'
    exact (hcsW c hcm).indices.1
  case idxTele =>
    have hP : E.IsTele d.uvars [] (d.params ++ Tj.indices) :=
      hPT.append (by simpa using hTW.indices)
    simpa using (hP.mono hle).onCtx (Γ := []) trivial
  case bodyTy =>
    intro q c ls hq hls hlen
    obtain ⟨-, hr⟩ := hdf hq
    have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
        d.recUVars := by simp [VInductDecl.iotaRule]
    rw [hu] at hr
    obtain ⟨-, eT, eR⟩ := iotaRuleA_instL (c := c) (q := q) hj hn hlen
    have h2 := hr.instL hls
    rw [eT, eR] at h2
    have := (hI LModel.U).lams_inv hE (Γ := []) trivial h2
    rw [List.append_nil] at this
    exact this.mono hle
  case args =>
    intro q c ls hq hls hlen
    obtain ⟨hΓ, hLb⟩ := hlhs hq hls hlen
    have h := VEnv.HasType.const (Γ := []) hc hls hlen
    rw [recType_eq, instL_foralls, recCod_instL] at h
    obtain ⟨u, hX⟩ := hRty.instL hls
    rw [instL_foralls, recCod_instL] at hX
    have hcl : (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).ClosedN :=
      VEnv.IsDefEq.closedN hE hX trivial
    have hf : E.HasType LModel.U ((iotaCtx d c).map (·.instL ls)).reverse
        (.const (d.recName j) ls)
        ((VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).subst Subst.dflt) := by
      rw [hcl.subst_eq Subst.Fixes.zero]; exact h.weak0 hE
    have hAs := VEnv.isTele_of_foralls hE hX
    have hlenA : (iotaArgsA d Tj c ls).length = (recArgTys d j Tj ls).length := by
      rw [length_iotaArgsA, length_recArgTys, (hcsW c ?_).indices.1]
      obtain ⟨T, hT', hcm⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq)
      cases hj.symm.trans hT'; exact hcm
    have W := (hI LModel.U).appN_invT hE hΓ hf .nil hAs hLb hlenA
    exact ⟨hlenA, hlenA, by simpa using W.mono hle⟩


end Labelled
end Lean4Lean
