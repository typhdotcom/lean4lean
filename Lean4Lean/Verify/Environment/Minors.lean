import Lean4Lean.Verify.Environment.RecInfos

/-!
# Verifying `mkRecInfos`' minor premises

`mkRecInfos.loopInd2` opens, for each constructor of the block, its fields from the `CtorData`
recorded by `checkConstructors`, an inductive hypothesis per recursive field via
`mapIHConclusion`, and the minor premise over them. Because every field's normalized type was
computed once in `checkConstructors`, `loopCtorArgs` and `loopU` perform no reduction of their own.
-/

namespace Lean4Lean
open Lean hiding Environment Exception
open Kernel

namespace AddInductive

/-! ## Bound-variable contexts and lifting -/

theorem bvCtx_append_cons (xs : List VExpr) (x : VExpr) (Δ : VLCtx) :
    bvCtx (x :: xs) ++ Δ = bvCtx xs ++ (none, .vlam x) :: Δ := by
  simp [bvCtx]

theorem bvCtx_toCtx (xs : List VExpr) (Δ : VLCtx) :
    (bvCtx xs ++ Δ).toCtx = xs.reverse ++ Δ.toCtx := by
  induction xs generalizing Δ with
  | nil => rfl
  | cons x xs ih => rw [bvCtx_append_cons, ih]; simp [VLCtx.toCtx]

theorem bvCtx_append (xs ys : List VExpr) : bvCtx (xs ++ ys) = bvCtx ys ++ bvCtx xs := by
  simp [bvCtx]

theorem bvCtx_instL (xs : List VExpr) (ls : List VLevel) (Δ : VLCtx) :
    (bvCtx xs ++ Δ).instL ls = bvCtx (xs.map (·.instL ls)) ++ Δ.instL ls := by
  simp [VLCtx.instL_eq_map, bvCtx, VLocalDecl.instL, Function.comp_def]

theorem bvCtx_vlam_entries {Δ : VLCtx} (h : ∀ x ∈ Δ, ∃ A, x.2 = .vlam A) (xs : List VExpr) :
    ∀ x ∈ bvCtx xs ++ Δ, ∃ A, x.2 = .vlam A := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [bvCtx, List.mem_reverse, List.mem_map] at hx
    obtain ⟨A, -, rfl⟩ := hx
    exact ⟨A, rfl⟩
  · exact h x hx

theorem _root_.Lean4Lean.VLCtx.WF.append_right {env : VEnv} {U : Nat} :
    ∀ {Δ₁ Δ₂ : VLCtx}, (Δ₁ ++ Δ₂).WF env U → Δ₂.WF env U
  | [], _, h => h
  | _ :: Δ₁, _, h => VLCtx.WF.append_right (Δ₁ := Δ₁) h.1

theorem find?_bvCtx_fvar {fv : FVarId} :
    ∀ (xs : List VExpr) {Δ : VLCtx} {p : Nat} {A : VExpr}, Δ.find? (.inr fv) = some (.bvar p, A) →
      ∃ A', (bvCtx xs ++ Δ).find? (.inr fv) = some (.bvar (p + xs.length), A')
  | [], _, _, _, h => ⟨_, h⟩
  | x :: xs, Δ, p, A, h => by
    rw [bvCtx_append_cons]
    have h' : VLCtx.find? ((none, .vlam x) :: Δ) (.inr fv) =
        some (.bvar (p + 1), A.liftN 1) := by
      simp [VLCtx.find?, VLCtx.next, h, VLocalDecl.depth, VExpr.liftN, liftVar]; omega
    obtain ⟨A', hA'⟩ := find?_bvCtx_fvar xs h'
    exact ⟨A', by rw [hA']; simp; omega⟩

theorem find?_bvCtx_bvar {Δ : VLCtx} : ∀ (xs : List VExpr) {i : Nat}, i < xs.length →
    ∃ A, (bvCtx xs ++ Δ).find? (.inl i) = some (.bvar i, A) := by
  intro xs
  obtain ⟨L, rfl⟩ : ∃ L, xs = L.reverse := ⟨xs.reverse, by simp⟩
  induction L with
  | nil => intro i h; simp at h
  | cons x L ih =>
    intro i hi
    rw [List.reverse_cons] at hi ⊢
    generalize L.reverse = xs at ih hi ⊢
    rw [bvCtx_snoc]
    cases i with
    | zero =>
      exact ⟨(VLocalDecl.vlam x).type, by simp [VLCtx.find?, VLCtx.next, VLocalDecl.value]⟩
    | succ i =>
      obtain ⟨A, hA⟩ := ih (i := i) (by simp at hi; omega)
      exact ⟨A.liftN 1, by
        simp [VLCtx.find?, VLCtx.next, hA, VLocalDecl.depth, VExpr.liftN, liftVar]; omega⟩

theorem ParamsAt.bvCtx {Δ : VLCtx} {k : Nat} {pfvs : List FVarId} (h : ParamsAt Δ k pfvs) :
    ∀ (ys : List VExpr), ParamsAt (bvCtx ys ++ Δ) (k + ys.length) pfvs := by
  intro ys
  obtain ⟨L, rfl⟩ : ∃ L, ys = L.reverse := ⟨ys.reverse, by simp⟩
  induction L with
  | nil => simpa using h
  | cons y L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = ys at ih ⊢
    rw [bvCtx_snoc, List.cons_append]
    simpa [Nat.add_assoc] using ih.cons_vlam (o := none) (A := y) nofun

theorem _root_.Lean4Lean.VLCtx.FVLift'.bvCtx {Δ Δ' : VLCtx} {ρ : Lift}
    (W : VLCtx.FVLift' Δ Δ' 0 ρ 0) : ∀ xs : List VExpr,
    VLCtx.FVLift' (AddInductive.bvCtx xs ++ Δ)
      (AddInductive.bvCtx (xs.zipIdx.map fun (A, i) => A.lift' (ρ.consN i)) ++ Δ')
      xs.length ρ xs.length := by
  intro xs
  obtain ⟨L, rfl⟩ : ∃ L, xs = L.reverse := ⟨xs.reverse, by simp⟩
  induction L with
  | nil => simpa using W
  | cons x L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = xs at ih ⊢
    have := ih.cons_bvar (.vlam x)
    simpa [bvCtx_snoc, List.zipIdx_append, VLocalDecl.lift', VLocalDecl.depth] using this

theorem _root_.List.zipIdx_take' {α} : ∀ (l : List α) (i k : Nat),
    (l.take i).zipIdx k = (l.zipIdx k).take i
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: l, i + 1, k => by simp [List.zipIdx_take' l i (k + 1)]

/-- Bound variables whose types a typed `foralls` opens extend a well-formed context. -/
theorem bvCtx_wf_of_foralls {env : VEnv} {U : Nat} (henv : env.Ordered) :
    ∀ (xs : List VExpr) {Δ : VLCtx} {e : VExpr}, Δ.WF env U →
      env.IsType U Δ.toCtx (VExpr.foralls xs e) →
      (bvCtx xs ++ Δ).WF env U ∧ env.IsType U (bvCtx xs ++ Δ).toCtx e
  | [], _, _, hΔ, he => ⟨hΔ, he⟩
  | x :: xs, Δ, e, hΔ, he => by
    obtain ⟨hx, hb⟩ := he.forallE_inv henv
    rw [bvCtx_append_cons]
    exact bvCtx_wf_of_foralls henv xs (Δ := (none, .vlam x) :: Δ) ⟨hΔ, nofun, hx⟩ hb

/-- Bound variables whose types a typed `lams` opens extend a well-formed context. -/
theorem bvCtx_wf_of_lams {env : VEnv} {U : Nat} (henv : env.Ordered) :
    ∀ (xs : List VExpr) {Δ : VLCtx} {e : VExpr}, Δ.WF env U →
      (VExpr.lams xs e).WF env U Δ.toCtx →
      (bvCtx xs ++ Δ).WF env U ∧ e.WF env U (bvCtx xs ++ Δ).toCtx
  | [], _, _, hΔ, he => ⟨hΔ, he⟩
  | x :: xs, Δ, e, hΔ, he => by
    obtain ⟨hx, hb⟩ := VExpr.WF.lam_inv henv hΔ.toCtx he
    rw [bvCtx_append_cons]
    exact bvCtx_wf_of_lams henv xs (Δ := (none, .vlam x) :: Δ) ⟨hΔ, nofun, hx⟩ hb

/-- A translation in the small context `Mk`, under bound variables, in a view `V` of the kernel's
context that `Mk` lifts into, at the recursor's level parameters. -/
theorem trExprS_reseat {env : VEnv} {Us : List Name} (henv : env.WF) {V : TypeChecker.MLCtx}
    {cT : VContext} {pre : List Name} (hpre : ∀ u ∈ pre, u ∉ cT.lparams)
    (hUs : Us = pre ++ cT.lparams) (hle : cT.venv ≤ env) {Mk : TypeChecker.MLCtx} {ρ : Lift}
    (W : VLCtx.FVLift' (Mk.instL (VLevel.shift pre.length cT.lparams.length)).vlctx V.vlctx 0 ρ 0)
    (ys : List VExpr)
    (hΔ : (bvCtx (ys.zipIdx.map fun (B, i) =>
      (B.instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ.consN i)) ++ V.vlctx).WF
        env Us.length)
    {e : Expr} {e' : VExpr} (he : TrExprS cT.venv cT.lparams (bvCtx ys ++ Mk.vlctx) e e') :
    TrExprS env Us (bvCtx (ys.zipIdx.map fun (B, i) =>
      (B.instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ.consN i)) ++ V.vlctx) e
      ((e'.instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ.consN ys.length)) := by
  have h1 := he.lparams_append hpre
  rw [bvCtx_instL, ← TypeChecker.MLCtx.vlctx_instL] at h1
  have W' := W.bvCtx (ys.map (·.instL (VLevel.shift pre.length cT.lparams.length)))
  rw [List.zipIdx_map, List.map_map, List.length_map] at W'
  subst hUs
  exact (h1.mono hle).weakFV' henv.ordered W' (by simpa [Function.comp_def] using hΔ)

/-- A translation in the small context, in a view of the kernel's context that extends it. -/
theorem Sub.trExprS_to [VEnv.Injective] {X pre ρ cs cb} (H : Sub X pre ρ cs cb) {N : TypeChecker.MLCtx} {ρ' : Lift}
    (W : VLCtx.FVLift' (cs.mlctx.instL (VLevel.shift pre.length cs.lparams.length)).vlctx
      N.vlctx 0 ρ' 0) (hN : N.vlctx.WF cb.venv cb.lparams.length) {e : Expr} {E : VExpr}
    (he : cs.TrExprS e E) :
    TrExprS cb.venv cb.lparams N.vlctx e
      ((E.instL (VLevel.shift pre.length cs.lparams.length)).lift' ρ') := by
  have h1 := he.lparams_append H.pre_fresh
  rw [← TypeChecker.MLCtx.vlctx_instL, ← H.lparams] at h1
  exact (h1.mono H.venv).weakFV' cb.tc.Ewf.ordered W hN

theorem Sub.isDefEq_to [VEnv.Injective] {X pre ρ cs cb} (H : Sub X pre ρ cs cb) {N : TypeChecker.MLCtx} {ρ' : Lift}
    (W : VLCtx.FVLift' (cs.mlctx.instL (VLevel.shift pre.length cs.lparams.length)).vlctx
      N.vlctx 0 ρ' 0) {e₁ e₂ A : VExpr}
    (h : cs.venv.IsDefEq cs.lparams.length cs.vlctx.toCtx e₁ e₂ A) :
    cb.venv.IsDefEq cb.lparams.length N.vlctx.toCtx
      ((e₁.instL (VLevel.shift pre.length cs.lparams.length)).lift' ρ')
      ((e₂.instL (VLevel.shift pre.length cs.lparams.length)).lift' ρ')
      ((A.instL (VLevel.shift pre.length cs.lparams.length)).lift' ρ') := by
  have hls : ∀ l ∈ VLevel.shift pre.length cs.lparams.length, l.WF cb.lparams.length := by
    rw [H.lparams]; simpa using VLevel.shift_wf
  have h1 := (h.instL hls).mono H.venv
  have W' := W.toCtx
  rw [TypeChecker.MLCtx.vlctx_instL, VLCtx.instL_toCtx] at W'
  exact h1.weak' cb.tc.Ewf.ordered W'

theorem Sub.isType_to [VEnv.Injective] {X pre ρ cs cb} (H : Sub X pre ρ cs cb) {N : TypeChecker.MLCtx} {ρ' : Lift}
    (W : VLCtx.FVLift' (cs.mlctx.instL (VLevel.shift pre.length cs.lparams.length)).vlctx
      N.vlctx 0 ρ' 0) {A : VExpr} (h : cs.IsType A) :
    cb.venv.IsType cb.lparams.length N.vlctx.toCtx
      ((A.instL (VLevel.shift pre.length cs.lparams.length)).lift' ρ') :=
  let ⟨_, h⟩ := h; ⟨_, H.isDefEq_to W h⟩

theorem VContext.push_congr {c : VContext} {name : Name} {ty : Expr} {ty₁ ty₂ : VExpr}
    {bi : BinderInfo} (e : ty₁ = ty₂) (h1 h2 h1' h2') :
    c.push name ty ty₁ bi h1 h2 = c.push name ty ty₂ bi h1' h2' := by subst e; rfl

/-- The part of a small context below its top `n` variables. -/
theorem Sub.dropN {X : Name → Prop} {pre : List Name} {ρ : Lift} {c : VContext}
    {M : TypeChecker.MLCtx} {hM : M.WF c.venv c.lparams} {cb : VContext}
    (H : Sub X pre ρ (c.small M hM) cb) (n : Nat) (hn : n ≤ M.length) :
    ∃ ρ', Sub X pre ρ' (c.small (M.dropN n hn) (hM.dropN n hn)) cb := by
  obtain ⟨ρ₁, W₁⟩ := TypeChecker.MLCtx.fvlift_dropN
    (M.instL (VLevel.shift pre.length c.lparams.length)) n
    (by rw [TypeChecker.MLCtx.length_instL]; exact hn)
  rw [TypeChecker.MLCtx.dropN_instL _ _ _ hn] at W₁
  refine ⟨ρ₁.comp ρ, { H with
    lift := W₁.comp H.lift
    lctx := (fun fv hfv => ?_)
    notKernel := (fun fv hfv => H.notKernel fv (TypeChecker.MLCtx.dropN_fvars_subset n hn hfv)) }⟩
  have hfv' := TypeChecker.MLCtx.dropN_fvars_subset n hn hfv
  refine (H.lctx fv hfv').trans ?_
  show ((M.lctx.find? fv).map _) = ((M.dropN n hn).lctx.find? fv).map _
  rw [hM.find?_dropN n hn hfv]

/-- The part of a small context below its top `n` variables, named. -/
theorem Sub.dropN' {X : Name → Prop} {pre : List Name} {ρ : Lift} {c : VContext}
    {M : TypeChecker.MLCtx} {hM : M.WF c.venv c.lparams} {cb : VContext}
    (H : Sub X pre ρ (c.small M hM) cb) (n : Nat) (hn : n ≤ M.length) {M' : TypeChecker.MLCtx}
    (hM' : M'.WF c.venv c.lparams) (e : M.dropN n hn = M') :
    ∃ ρ', Sub X pre ρ' (c.small M' hM') cb := by
  subst e; exact H.dropN n hn

/-- The top `n` variables of a telescope context, skipped. -/
theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.fvlift_top : ∀ (n : Nat)
    {m : TypeChecker.MLCtx} {fvs₁ fvs₂ : List FVarId} {tys₁ tys₂ : List VExpr},
    fvs₂.length = n → m.IsTele (fvs₁ ++ fvs₂) (tys₁ ++ tys₂) → fvs₂.length = tys₂.length →
    ∀ hk, VLCtx.FVLift' (m.dropN n hk).vlctx m.vlctx 0 (Lift.skipN .refl n) 0
  | 0, _, _, _, _, _, _, _, _, _ => .refl
  | n + 1, m, fvs₁, fvs₂, tys₁, tys₂, hn, h, hlen, hk => by
    obtain ⟨tys₂, ty, rfl⟩ : ∃ a b, tys₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat tys₂).resolve_left (by rintro rfl; simp_all)
    obtain ⟨fvs₂, fv, rfl⟩ : ∃ a b, fvs₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat fvs₂).resolve_left (by rintro rfl; simp at hn)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen hn
    rw [← List.append_assoc, ← List.append_assoc] at h
    obtain ⟨name, ty', bi, m', rfl, h'⟩ := h.snoc_inv
    have := (fvlift_top n hn h' hlen (by simp [TypeChecker.MLCtx.length] at hk; omega)).skip_fvar
      (fv, ty'.fvarsList) (.vlam ty)
    simpa [TypeChecker.MLCtx.dropN, TypeChecker.MLCtx.vlctx, VLocalDecl.depth] using this

/-- The lift from the parameters and `k` fields to the parameters, `a` binders, all `m` fields
and `r` more binders: what `reseat` does. -/
def reseatLift (a k m r : Nat) : Lift :=
  (Lift.skipN .refl (m - k)).comp (((Lift.skipN .refl a).consN m).comp (Lift.skipN .refl r))

theorem lift'_reseatLift (e : VExpr) (a k m r l : Nat) :
    e.lift' ((reseatLift a k m r).consN l) = e.reseat a k m r l := by
  simp only [reseatLift, Lift.consN_comp, VExpr.lift'_comp, Lift.consN_consN,
    VExpr.lift'_consN_skipN, VExpr.reseat]
  rw [VExpr.liftN'_comm _ _ _ _ _ (by omega), VExpr.liftN'_liftN' (Nat.le_refl _) (by omega)]
  congr 1; omega

theorem lift'_reseatLift0 (e : VExpr) (a k m r : Nat) :
    e.lift' (reseatLift a k m r) = e.reseat a k m r 0 := lift'_reseatLift e a k m r 0

theorem _root_.List.Forall₂.drop' {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} (n : Nat), List.Forall₂ R l₁ l₂ →
      List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | _, _, 0, h => h
  | [], [], _ + 1, .nil => .nil
  | _ :: _, _ :: _, n + 1, .cons _ h => List.Forall₂.drop' n h

theorem _root_.List.Forall₂.drop_append {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, l₁.length = m₁.length →
      List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) → List.Forall₂ R l₂ m₂
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, hl, .cons _ h => List.Forall₂.drop_append (Nat.succ.inj hl) h

theorem _root_.List.Forall₂.take_append {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, l₁.length = m₁.length →
      List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) → List.Forall₂ R l₁ m₁
  | [], _, [], _, _, _ => .nil
  | _ :: _, _, _ :: _, _, hl, .cons h t => .cons h (List.Forall₂.take_append (Nat.succ.inj hl) t)

theorem _root_.Array.toList_slice_from {α} (a : Array α) (n : Nat) :
    (a[n:] : Array α).toList = a.toList.drop n := by
  rw [Subarray.copy_eq_toArray, Subarray.toList_toArray, Subarray.toList_eq_drop_take]
  simp only [Array.array_toSubarray, Array.start_toSubarray, Array.stop_toSubarray]
  rw [Nat.min_self, ← Array.length_toList, List.take_length]
  by_cases h : n ≤ a.toList.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

theorem ofFn_bvar_toList (k : Nat) :
    (Array.ofFn fun i : Fin k => Expr.bvar (k - 1 - i.1)).toList =
      (List.range k).reverse.map Expr.bvar := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_reverse, List.getElem_range]

/-- The head of an application spine. -/
def _root_.Lean4Lean.VExpr.appHead : VExpr → VExpr
  | .app f _ => f.appHead
  | e => e

theorem _root_.Lean4Lean.VExpr.appHead_appN : ∀ (e : VExpr) (as : List VExpr),
    (e.appN as).appHead = e.appHead
  | _, [] => rfl
  | e, a :: as => by simp [VExpr.appN, appHead_appN (.app e a) as, VExpr.appHead]

/-! ## Pure lemmas on `getIIndices`, `recArgIdx?`, `checkIHBinders`, and `mapIHConclusion` -/

theorem _root_.Lean4Lean.VLCtx.FVLift'.fvars_subset {Δ Δ' : VLCtx} {dk ρ k}
    (W : VLCtx.FVLift' Δ Δ' dk ρ k) : ∀ x ∈ Δ.fvars, x ∈ Δ'.fvars := by
  induction W with
  | refl => exact fun _ h => h
  | skip_fvar _ _ _ ih => intro x hx; exact .tail _ (ih x hx)
  | cons_fvar _ _ _ _ ih =>
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · exact .head _
    · exact .tail _ (ih x hx)
  | cons_bvar _ _ ih => exact ih

theorem _root_.Lean4Lean.VLCtx.instL_fvars (ls : List VLevel) :
    ∀ (Δ : VLCtx), (Δ.instL ls).fvars = Δ.fvars
  | [] => rfl
  | (none, _) :: Δ => VLCtx.instL_fvars ls Δ
  | (some p, _) :: Δ => congrArg (p.1 :: ·) (VLCtx.instL_fvars ls Δ)

theorem getIIndices_eq {stats : InductiveStats} {t : Expr} {j : Nat}
    (h : isValidIndApp? stats t = some j) :
    (getIIndices stats t).1 = j ∧
    (getIIndices stats t).2.toList = t.getAppArgsList.drop stats.params.size := by
  refine ⟨by simp [getIIndices, h], ?_⟩
  simp only [getIIndices]
  rw [Array.toList_slice_from, Expr.getAppArgs_eq]

theorem getAppFn_instantiate1' (x : FVarId) : ∀ (e : Expr) (d : Nat),
    (e.instantiate1' (.fvar x) d).getAppFn = e.getAppFn.instantiate1' (.fvar x) d
  | .app f b, d => by
    simp only [Expr.instantiate1', Expr.getAppFn]
    exact getAppFn_instantiate1' x f d
  | .bvar i, d => by
    simp only [Expr.instantiate1', Expr.getAppFn]
    split
    · rfl
    · split <;> simp [Expr.liftLooseBVars', Expr.getAppFn]
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _
  | .lam _ _ _ _, _ | .forallE _ _ _ _, _ | .letE _ _ _ _ _, _ | .lit _, _
  | .mdata _ _, _ | .proj _ _ _, _ => by simp [Expr.instantiate1', Expr.getAppFn]

theorem getAppArgsRevList_instantiate1' (x : FVarId) : ∀ (e : Expr) (d : Nat),
    (e.instantiate1' (.fvar x) d).getAppArgsRevList = e.getAppArgsRevList.map (·.instantiate1' (.fvar x) d)
  | .app f b, d => by
    simp only [Expr.instantiate1', Expr.getAppArgsRevList, List.map_cons]
    exact congrArg _ (getAppArgsRevList_instantiate1' x f d)
  | .bvar i, d => by
    simp only [Expr.instantiate1', Expr.getAppArgsRevList, List.map_nil]
    split
    · rfl
    · split <;> simp [Expr.liftLooseBVars', Expr.getAppArgsRevList]
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _
  | .lam _ _ _ _, _ | .forallE _ _ _ _, _ | .letE _ _ _ _ _, _ | .lit _, _
  | .mdata _ _, _ | .proj _ _ _, _ => by simp [Expr.instantiate1', Expr.getAppArgsRevList]

theorem getAppArgsList_instantiate1' (x : FVarId) (e : Expr) (d : Nat) :
    (e.instantiate1' (.fvar x) d).getAppArgsList = e.getAppArgsList.map (·.instantiate1' (.fvar x) d) := by
  rw [← Expr.getAppArgsRevList_reverse, getAppArgsRevList_instantiate1', ← List.map_reverse,
    Expr.getAppArgsRevList_reverse]

theorem anySub_const_instantiate1' {p : Expr → Bool}
    (hp : ∀ e, (∀ c us, e ≠ .const c us) → p e = false) (x : FVarId) :
    ∀ (e : Expr) (d : Nat),
      (e.instantiate1' (.fvar x) d).anySub p = e.anySub p := by
  intro e
  induction e with
  | bvar i =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub, hp (.bvar i) (fun _ _ h => by cases h)]
    split
    · simp [Expr.anySub, hp (.bvar _) (fun _ _ h => by cases h)]
    · split
      · simp [Expr.liftLooseBVars', Expr.anySub, hp (.fvar x) (fun _ _ h => by cases h)]
      · simp [Expr.anySub, hp (.bvar _) (fun _ _ h => by cases h)]
  | const c us => intro d; simp [Expr.instantiate1', Expr.anySub]
  | fvar _ | mvar _ | sort _ | lit _ =>
    intro d; simp [Expr.instantiate1', Expr.anySub]
  | app f a ih1 ih2 =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub,
      hp (.app _ _) (fun _ _ h => by cases h), Bool.false_or]
    rw [ih1 d, ih2 d]
  | lam _ dom body _ ih1 ih2 =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub,
      hp (.lam _ _ _ _) (fun _ _ h => by cases h), Bool.false_or]
    rw [ih1 d, ih2 (d + 1)]
  | forallE _ dom body _ ih1 ih2 =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub,
      hp (.forallE _ _ _ _) (fun _ _ h => by cases h), Bool.false_or]
    rw [ih1 d, ih2 (d + 1)]
  | letE _ ty val body _ ih1 ih2 ih3 =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub,
      hp (.letE _ _ _ _ _) (fun _ _ h => by cases h), Bool.false_or]
    rw [ih1 d, ih2 d, ih3 (d + 1)]
  | mdata _ b ih =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub,
      hp (.mdata _ _) (fun _ _ h => by cases h), Bool.false_or]
    exact ih d
  | proj _ _ b ih =>
    intro d
    simp only [Expr.instantiate1', Expr.anySub,
      hp (.proj _ _ _) (fun _ _ h => by cases h), Bool.false_or]
    exact ih d

theorem hasIndOcc_instantiate1' {indConsts : Array Expr} (x : FVarId) (e : Expr) (d : Nat) :
    hasIndOcc indConsts (e.instantiate1' (.fvar x) d) = hasIndOcc indConsts e := by
  rw [hasIndOcc_eq, hasIndOcc_eq]
  refine anySub_const_instantiate1' (fun e h => ?_) x e d
  cases e with
  | const c us => exact (h c us rfl).elim
  | _ => rfl

theorem eqv'_const_instantiate1' (x : FVarId) {c : Name} {us : List Level} (e : Expr) (d : Nat) :
    (e.instantiate1' (.fvar x) d == .const c us) = (e == .const c us) := by
  cases e with
  | bvar i =>
    simp only [Expr.instantiate1']
    split
    · simp [(· == ·), Expr.eqv_eq, Expr.eqv']
    · split <;> simp [Expr.liftLooseBVars', (· == ·), Expr.eqv_eq, Expr.eqv']
  | const c' us' => rfl
  | _ => simp [Expr.instantiate1', (· == ·), Expr.eqv_eq, Expr.eqv']

theorem eqv'_fvar_instantiate1' {x fv : FVarId} (hne : fv ≠ x) (e : Expr) (d : Nat) :
    (Expr.fvar fv == e.instantiate1' (.fvar x) d) = (Expr.fvar fv == e) := by
  cases e with
  | bvar i =>
    simp only [Expr.instantiate1']
    split
    · simp [(· == ·), Expr.eqv_eq, Expr.eqv']
    · split
      · cases fv; cases x
        simp only [Expr.liftLooseBVars', (· == ·), Expr.eqv_eq, Expr.eqv']
        exact beq_eq_false_iff_ne.mpr fun h => hne (by subst h; rfl)
      · simp [(· == ·), Expr.eqv_eq, Expr.eqv']
  | fvar _ => rfl
  | _ => simp [Expr.instantiate1', (· == ·), Expr.eqv_eq, Expr.eqv']

theorem isValidIndApp?_instantiate1' {stats : InductiveStats} {pfvs : List FVarId}
    {types : List InductiveType}
    (hpar : stats.params.toList = pfvs.map .fvar)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {x : FVarId} (hx : x ∉ pfvs) (e : Expr) (d : Nat) :
    isValidIndApp? stats (e.instantiate1' (.fvar x) d) = isValidIndApp? stats e := by
  have hidx : ∀ i < stats.indConsts.size,
      isValidIndAppIdx stats i
        (e.instantiate1' (.fvar x) d).getAppFn
        (e.instantiate1' (.fvar x) d).getAppArgs =
      isValidIndAppIdx stats i e.getAppFn e.getAppArgs := by
    intro i hi
    have hit : i < types.length := by rw [← Array.length_toList, hind] at hi; simpa using hi
    have hic : stats.indConsts[i]! = .const types[i].name stats.levels := by
      rw [getElem!_pos stats.indConsts i hi]
      have := congrArg (·[i]?) hind
      simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hi, List.getElem?_map,
        List.getElem?_eq_getElem hit, Option.map_some, Option.some.injEq] at this
      exact this
    have hargs1 : (e.instantiate1' (.fvar x) d).getAppArgs =
        (e.getAppArgsList.map (·.instantiate1' (.fvar x) d)).toArray := by
      rw [Expr.getAppArgs_eq, getAppArgsList_instantiate1']
    have hargs2 : e.getAppArgs = e.getAppArgsList.toArray := Expr.getAppArgs_eq
    have hfn : ((e.instantiate1' (.fvar x) d).getAppFn == stats.indConsts[i]!) =
        (e.getAppFn == stats.indConsts[i]!) := by
      rw [getAppFn_instantiate1', hic, eqv'_const_instantiate1']
    have hpar_eq : ∀ j, j < stats.params.size →
        (stats.params[j]! != (e.instantiate1' (.fvar x) d).getAppArgs[j]!) =
        (stats.params[j]! != e.getAppArgs[j]!) := by
      intro j hj
      have hj' : j < pfvs.length := by rw [← Array.length_toList, hpar] at hj; simpa using hj
      have hpj : stats.params[j]! = .fvar pfvs[j] := by
        rw [getElem!_pos stats.params j hj]
        have := congrArg (·[j]?) hpar
        simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hj, List.getElem?_map,
          List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] at this
        exact this
      rw [hpj, hargs1, hargs2]
      by_cases hja : j < e.getAppArgsList.length
      · rw [getElem!_pos _ j (by simp [hja]), getElem!_pos _ j (by simp [hja])]
        simp only [List.getElem_toArray, List.getElem_map, bne]
        rw [eqv'_fvar_instantiate1' (x := x) (fv := pfvs[j]) (fun he => hx (he ▸ List.getElem_mem hj'))]
      · rw [getElem!_neg _ j (by simp; omega), getElem!_neg _ j (by simp; omega)]
    have hocc_eq : ∀ j, j < e.getAppArgs.size →
        hasIndOcc stats.indConsts (e.instantiate1' (.fvar x) d).getAppArgs[j]! =
        hasIndOcc stats.indConsts e.getAppArgs[j]! := by
      intro j hj
      have hj' : j < e.getAppArgsList.length := by rw [hargs2] at hj; simpa using hj
      rw [hargs1, hargs2, getElem!_pos _ j (by simp [hj']), getElem!_pos _ j (by simp [hj'])]
      simp only [List.getElem_toArray, List.getElem_map]
      exact hasIndOcc_instantiate1' x _ d
    have hsz : (e.instantiate1' (.fvar x) d).getAppArgs.size = e.getAppArgs.size := by
      rw [hargs1, hargs2]; simp
    unfold isValidIndAppIdx
    simp only [hfn, hsz]
    have hfor1 : ∀ l : List Nat, (∀ j ∈ l, j < stats.params.size) →
        forIn (m := Id) l ((none : Option Bool), ()) (fun j _ =>
          if (stats.params[j]! != (e.instantiate1' (.fvar x) d).getAppArgs[j]!) = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) =
        forIn (m := Id) l ((none : Option Bool), ()) (fun j _ =>
          if (stats.params[j]! != e.getAppArgs[j]!) = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.forIn_cons]
        rw [hpar_eq a (hl a (.head _))]
        split
        · rfl
        · exact ih fun j hj => hl j (.tail _ hj)
    have hfor2 : ∀ l : List Nat, (∀ j ∈ l, j < e.getAppArgs.size) →
        forIn (m := Id) l ((none : Option Bool), ()) (fun j _ =>
          if hasIndOcc stats.indConsts (e.instantiate1' (.fvar x) d).getAppArgs[j]! = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) =
        forIn (m := Id) l ((none : Option Bool), ()) (fun j _ =>
          if hasIndOcc stats.indConsts e.getAppArgs[j]! = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.forIn_cons]
        rw [hocc_eq a (hl a (.head _))]
        split
        · rfl
        · exact ih fun j hj => hl j (.tail _ hj)
    have h1 : forIn (m := Id) [:stats.params.size] ((none : Option Bool), ()) (fun j _ =>
          if (stats.params[j]! != (e.instantiate1' (.fvar x) d).getAppArgs[j]!) = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) =
        forIn (m := Id) [:stats.params.size] ((none : Option Bool), ()) (fun j _ =>
          if (stats.params[j]! != e.getAppArgs[j]!) = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
      exact hfor1 _ (fun j hj => by simp [List.mem_range'_1, Std.Legacy.Range.size] at hj; omega)
    have h2 : forIn (m := Id) [stats.params.size:e.getAppArgs.size] ((none : Option Bool), ()) (fun j _ =>
          if hasIndOcc stats.indConsts (e.instantiate1' (.fvar x) d).getAppArgs[j]! = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) =
        forIn (m := Id) [stats.params.size:e.getAppArgs.size] ((none : Option Bool), ()) (fun j _ =>
          if hasIndOcc stats.indConsts e.getAppArgs[j]! = true
          then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
      exact hfor2 _ (fun j hj => by simp [List.mem_range'_1, Std.Legacy.Range.size] at hj; omega)
    rw [h1, h2]
  unfold isValidIndApp?
  rw [Expr.withApp_eq, Expr.withApp_eq]
  have hfor : ∀ l : List Nat, (∀ i ∈ l, i < stats.indConsts.size) →
      forIn (m := Option) l ((none : Option Nat), ()) (fun i _ =>
        if isValidIndAppIdx stats i
          (e.instantiate1' (.fvar x) d).getAppFn
          (e.instantiate1' (.fvar x) d).getAppArgs = true
        then pure (ForInStep.done (some i, ())) else pure (.yield (none, ()))) =
      forIn (m := Option) l ((none : Option Nat), ()) (fun i _ =>
        if isValidIndAppIdx stats i e.getAppFn e.getAppArgs = true
        then pure (ForInStep.done (some i, ())) else pure (.yield (none, ()))) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.forIn_cons]
      rw [hidx a (hl a (.head _))]
      split
      · rfl
      · exact ih fun i hi => hl i (.tail _ hi)
  have hmain : forIn (m := Option) [:stats.indConsts.size] ((none : Option Nat), ()) (fun i _ =>
        if isValidIndAppIdx stats i
          (e.instantiate1' (.fvar x) d).getAppFn
          (e.instantiate1' (.fvar x) d).getAppArgs = true
        then pure (ForInStep.done (some i, ())) else pure (.yield (none, ()))) =
      forIn (m := Option) [:stats.indConsts.size] ((none : Option Nat), ()) (fun i _ =>
        if isValidIndAppIdx stats i e.getAppFn e.getAppArgs = true
        then pure (ForInStep.done (some i, ())) else pure (.yield (none, ()))) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    exact hfor _ (fun i hi => by simp [List.mem_range'_1, Std.Legacy.Range.size] at hi; omega)
  rw [hmain]

theorem isValidIndApp?_instantiateList {stats : InductiveStats} {pfvs : List FVarId}
    {types : List InductiveType}
    (hpar : stats.params.toList = pfvs.map .fvar)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {xs : List FVarId} (hdisj : ∀ x ∈ xs, x ∉ pfvs) (e : Expr) (d : Nat) :
    isValidIndApp? stats (e.instantiateList (xs.map .fvar) d) = isValidIndApp? stats e := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Expr.instantiateList]
    rw [ih (fun y hy => hdisj y (.tail _ hy))]
    exact isValidIndApp?_instantiate1' hpar hind (hdisj x (.head _)) e d

theorem isValidIndApp?_instantiateRev {stats : InductiveStats} {pfvs : List FVarId}
    {types : List InductiveType}
    (hpar : stats.params.toList = pfvs.map .fvar)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {xs : List FVarId} (hdisj : ∀ x ∈ xs, x ∉ pfvs) (e : Expr) :
    isValidIndApp? stats (e.instantiateRev (xs.map .fvar).toArray) = isValidIndApp? stats e := by
  rw [Expr.instantiateRev_eq_instantiate', Expr.instantiate'_eq_instantiateList (by simp [Expr.looseBVarRange'])]
  have hr : (xs.map Expr.fvar).toArray.toList.reverse = xs.reverse.map Expr.fvar := by simp
  rw [hr]
  exact isValidIndApp?_instantiateList hpar hind (fun x hx => hdisj x (List.mem_reverse.1 hx)) e 0

theorem isValidIndApp?_of_idx {stats : InductiveStats} {types : List InductiveType}
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    (hnames : (types.map (·.name)).Nodup)
    {j : Nat} (hj : j < types.length) {e : Expr}
    (hval : isValidIndAppIdx stats j e.getAppFn e.getAppArgs = true) :
    isValidIndApp? stats e = some j := by
  have hsz : stats.indConsts.size = types.length := by
    rw [← Array.length_toList, hind, List.length_map]
  have hindE : ∀ i (hi : i < types.length),
      stats.indConsts[i]! = .const types[i].name stats.levels := fun i hi => by
    rw [getElem!_pos stats.indConsts i (by omega)]
    have := congrArg (·[i]?) hind
    simp only [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : i < stats.indConsts.size),
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
    exact this
  have hne : ∀ i (hi : i < types.length), i ≠ j →
      isValidIndAppIdx stats i e.getAppFn e.getAppArgs = false := by
    intro i hi hneq
    cases hv : isValidIndAppIdx stats i e.getAppFn e.getAppArgs
    · rfl
    · exfalso
      have h1 := (isValidIndAppIdx_true hval).1
      have h2 := (isValidIndAppIdx_true hv).1
      rw [hindE j hj] at h1
      rw [hindE i hi] at h2
      have he1 := Expr.eqv'_const (by rw [← Expr.eqv_eq]; exact h1)
      have he2 := Expr.eqv'_const (by rw [← Expr.eqv_eq]; exact h2)
      rw [he1] at he2
      injection he2 with hnm _
      exact hneq ((List.Nodup.getElem_inj hnames (hi := by simpa) (hj := by simpa)).1 (by simpa using hnm.symm))
  unfold isValidIndApp?
  rw [Expr.withApp_eq, Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange : List.range' 0 (Std.Legacy.Range.size [:stats.indConsts.size]) 1 =
      List.range' 0 j 1 ++ j :: List.range' (j + 1) (types.length - j - 1) 1 := by
    have hs : Std.Legacy.Range.size [:stats.indConsts.size] = types.length := by
      simp [Std.Legacy.Range.size, hsz]
    rw [hs]
    have hsplit : List.range' 0 types.length 1 =
        List.range' 0 j 1 ++ List.range' j (types.length - j) 1 := by
      have := List.range'_append (s := 0) (m := j) (n := types.length - j) (step := 1)
      simpa [show j + (types.length - j) = types.length by omega] using this.symm
    rw [hsplit]
    congr 1
    rw [show types.length - j = (types.length - j - 1) + 1 by omega, List.range'_succ]
    rfl
  rw [hrange]
  have hrun : ∀ (l₁ l₂ : List Nat), (∀ i ∈ l₁, i < types.length ∧ i ≠ j) →
      forIn (m := Option) (l₁ ++ j :: l₂) ((none : Option Nat), ()) (fun i _ =>
        if isValidIndAppIdx stats i e.getAppFn e.getAppArgs = true
        then pure (ForInStep.done (some i, ())) else pure (.yield (none, ()))) =
      some (some j, ()) := by
    intro l₁ l₂ hl₁
    induction l₁ with
    | nil => simp [List.forIn_cons, hval, pure]
    | cons a l₁ ih =>
      obtain ⟨ha1, ha2⟩ := hl₁ a (.head _)
      simp only [List.cons_append, List.forIn_cons, hne a ha1 ha2, Bool.false_eq_true, ↓reduceIte,
        pure, bind]
      exact ih fun i hi => hl₁ i (.tail _ hi)
  have hres := hrun (List.range' 0 j 1) (List.range' (j + 1) (types.length - j - 1) 1)
    fun i hi => by simp [List.mem_range'_1] at hi; omega
  rw [hres]; rfl

theorem recArgIdx?_instantiate1' {stats : InductiveStats} {pfvs : List FVarId}
    {types : List InductiveType}
    (hpar : stats.params.toList = pfvs.map .fvar)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {x : FVarId} (hx : x ∉ pfvs) :
    ∀ (e : Expr) (d : Nat),
      recArgIdx? stats (e.instantiate1' (.fvar x) d) = recArgIdx? stats e := by
  intro e
  induction e with
  | forallE name dom body bi _ ih =>
    intro d
    simp only [Expr.instantiate1', recArgIdx?]
    exact ih (d + 1)
  | bvar i =>
    intro d
    have h1 := isValidIndApp?_instantiate1' hpar hind hx (.bvar i) d
    have hnot : ∀ name dom body bi,
        (Expr.bvar i).instantiate1' (.fvar x) d ≠ .forallE name dom body bi := by
      intro name dom body bi h
      simp only [Expr.instantiate1'] at h
      split at h
      · cases h
      · split at h <;> simp [Expr.liftLooseBVars'] at h
    cases he : (Expr.bvar i).instantiate1' (.fvar x) d with
    | forallE name dom body bi => exact (hnot name dom body bi he).elim
    | _ =>
      rw [he] at h1
      simpa [recArgIdx?] using h1
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro d
    show isValidIndApp? stats (Expr.instantiate1' _ (.fvar x) d) = isValidIndApp? stats _
    exact isValidIndApp?_instantiate1' hpar hind hx _ d

theorem recArgIdx?_instantiateList {stats : InductiveStats} {pfvs : List FVarId}
    {types : List InductiveType}
    (hpar : stats.params.toList = pfvs.map .fvar)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {xs : List FVarId} (hdisj : ∀ x ∈ xs, x ∉ pfvs) (e : Expr) (d : Nat) :
    recArgIdx? stats (e.instantiateList (xs.map .fvar) d) = recArgIdx? stats e := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Expr.instantiateList]
    rw [ih (fun y hy => hdisj y (.tail _ hy))]
    exact recArgIdx?_instantiate1' hpar hind (hdisj x (.head _)) e d

theorem recArgIdx?_instantiateRev {stats : InductiveStats} {pfvs : List FVarId}
    {types : List InductiveType}
    (hpar : stats.params.toList = pfvs.map .fvar)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {xs : List FVarId} (hdisj : ∀ x ∈ xs, x ∉ pfvs) (e : Expr) :
    recArgIdx? stats (e.instantiateRev (xs.map .fvar).toArray) = recArgIdx? stats e := by
  rw [Expr.instantiateRev_eq_instantiate', Expr.instantiate'_eq_instantiateList (by simp [Expr.looseBVarRange'])]
  have hr : (xs.map Expr.fvar).toArray.toList.reverse = xs.reverse.map Expr.fvar := by simp
  rw [hr]
  exact recArgIdx?_instantiateList hpar hind (fun x hx => hdisj x (List.mem_reverse.1 hx)) e 0

theorem recArgIdx?_noOcc {stats : InductiveStats} {B : Name → Prop}
    (hB : ∀ j, j < stats.indConsts.size → ∃ n us, stats.indConsts[j]! = .const n us ∧ B n) :
    ∀ {e : Expr}, e.SuppIn (BFree B) → recArgIdx? stats e = none := by
  intro e
  induction e with
  | forallE _ _ body _ _ ih =>
    intro h; exact ih h.2
  | _ =>
    intro h
    simp only [recArgIdx?]
    cases hval : isValidIndApp? stats _ with
    | none => rfl
    | some j =>
      exfalso
      obtain ⟨hj, hv⟩ := isValidIndApp?_some hval
      obtain ⟨hfn, -⟩ := isValidIndAppIdx_true hv
      obtain ⟨n, us, hI, hBn⟩ := hB j hj
      rw [hI] at hfn
      have hf := h.getAppFn
      cases hfe : Expr.getAppFn _ <;> rw [hfe] at hfn hf <;>
        simp only [(· == ·), Expr.eqv_eq, Expr.eqv', reduceCtorEq, Bool.false_eq_true] at hfn
      rename_i n' us'
      simp only [Bool.and_eq_true] at hfn
      obtain rfl : n' = n := beq_iff_eq.mp hfn.1
      exact hf.1 hBn

/-- Reading a recursive argument's shape and non-mention facts directly off its `deepWhnfField`
normal form `e`. -/
theorem recArgIdx?_tr {venv : VEnv} {Us : List Name} (hUs : Us.Nodup)
    {stats : InductiveStats} {types : List InductiveType} {pfvs : List FVarId}
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = Us.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    (hNM : NotMentionsOK venv Us stats types)
    {blockNames : NameSet} (hBN : ∀ t ∈ types, blockNames.contains t.name)
    {Mk : TypeChecker.MLCtx} {k : Nat} (hPA : ParamsAt Mk.vlctx k pfvs)
    (hMkV : ∀ x ∈ Mk.vlctx, ∃ A, x.2 = .vlam A) :
    ∀ {e : Expr} {ys : List VExpr} {E : VExpr} {j : Nat},
      (bvCtx ys ++ Mk.vlctx).WF venv Us.length →
      TrExprS venv Us (bvCtx ys ++ Mk.vlctx) e E →
      recArgIdx? stats e = some j →
      ∃ (As is : List VExpr) (hj : j < types.length),
        is.length = stats.nindices[j]! ∧
        E = .foralls As (.appN (.const types[j].name (VLevel.params Us.length))
          (VExpr.bvars pfvs.length (k + ys.length + As.length) ++ is)) ∧
        is.all (!·.mentions (types.map (·.name))) = true ∧
        (mkRecInfos.checkIHBinders blockNames e = .ok () →
          As.all (!·.mentions (types.map (·.name))) = true) ∧
        (∀ n us, e = .const n us → As = []) := by
  have hocc_of {e : Expr} (h : e.anySub (blockP blockNames) = false) :
      hasIndOcc stats.indConsts e = false := by
    rw [hasIndOcc_eq]
    refine anySub_mono (fun x hx => ?_) h
    obtain ⟨c, us, rfl, hc⟩ := (indOccP_spec hind).1 x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    exact hBN t ht
  intro e
  induction e with
  | forallE name dom body bi _ ih =>
    intro ys E j hΔ htr hrec
    cases htr with | forallE hdomT hbodyT hdom hbody => ?_
    rename_i A B
    have hΔ' : (bvCtx (ys ++ [A]) ++ Mk.vlctx).WF venv Us.length := by
      rw [bvCtx_snoc, List.cons_append]; exact ⟨hΔ, nofun, hdomT⟩
    have hbody' : TrExprS venv Us (bvCtx (ys ++ [A]) ++ Mk.vlctx) body B := by
      rw [bvCtx_snoc, List.cons_append]; exact hbody
    obtain ⟨As, is, hj, hisl, hBeq, hisM, hAsM, -⟩ := ih hΔ' hbody' hrec
    refine ⟨A :: As, is, hj, hisl, ?_, hisM, ?_, fun _ _ h => by cases h⟩
    · rw [hBeq]
      simp only [VExpr.foralls, List.length_append, List.length_singleton, List.length_cons,
        List.length_nil]
      have : k + (ys.length + (0 + 1)) + As.length = k + ys.length + (As.length + 1) := by omega
      rw [this]
    · intro hchk
      unfold mkRecInfos.checkIHBinders at hchk
      split at hchk
      · cases hchk
      · rename_i hnb
        simp only [Bool.not_eq_true] at hnb
        have hdomOcc : hasIndOcc stats.indConsts dom = false :=
          hocc_of ((anySubterm_blockP blockNames dom).symm.trans hnb)
        have hAM : A.mentions (types.map (·.name)) = false :=
          hNM hΔ (bvCtx_vlam_entries hMkV ys) hdom hdomOcc
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hAM, hAsM hchk⟩
  | _ =>
    intro ys E j hΔ htr hrec
    simp only [recArgIdx?] at hrec
    obtain ⟨hj', hval⟩ := isValidIndApp?_some hrec
    have hj : j < types.length := by rw [← Array.length_toList, hind] at hj'; simpa using hj'
    obtain ⟨is, hisl, hEeq, hisTr, hisOcc⟩ :=
      validIndApp_tr_shape hUs hpar hlev hind (hPA.bvCtx ys) hval hj htr
    refine ⟨[], is, hj, hisl, by simpa using hEeq, ?_, fun _ => rfl, fun _ _ _ => rfl⟩
    refine List.all_eq_true.2 fun b hb => ?_
    obtain ⟨a, ha, htrA⟩ := Lean4Lean.List.Forall₂.forall_exists_r hisTr b hb
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
    simpa using hNM hΔ (bvCtx_vlam_entries hMkV ys) htrA (hisOcc m hm)

/-- Translating `mapIHConclusion` when building `Expr.forallE` (the minor premise's inductive
hypothesis type). -/
theorem mapIHConclusion_tr_forallE [VEnv.Injective] {env : VEnv} {Us : List Name} (henv : env.WF)
    {cT : VContext} {pre : List Name} (hpre : ∀ u ∈ pre, u ∉ cT.lparams)
    (hUs : Us = pre ++ cT.lparams) (hle : cT.venv ≤ env)
    {stats : InductiveStats} {types : List InductiveType} {pfvs : List FVarId}
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = cT.lparams.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    (hLp : cT.lparams.Nodup)
    {Mk : TypeChecker.MLCtx} {k₀ : Nat} (hPA : ParamsAt Mk.vlctx k₀ pfvs)
    {V : TypeChecker.MLCtx} {ρ : Lift}
    (W : VLCtx.FVLift' (Mk.instL (VLevel.shift pre.length cT.lparams.length)).vlctx V.vlctx 0 ρ 0)
    {fvk : FVarId} {p : Nat} {A_k : VExpr} (hk : V.vlctx.find? (.inr fvk) = some (.bvar p, A_k))
    {j : Nat} (hj : j < types.length)
    {mkHead : Nat → Array Expr → Expr} {headE : Expr} {headV : VExpr}
    (hHead : ∀ args, mkHead j args = mkAppN headE args)
    {is : List VExpr} :
    ∀ (uiTy : Expr) (ys As : List VExpr),
      let sh := VLevel.shift pre.length cT.lparams.length
      let xs := (ys ++ As).zipIdx.map fun (B, i) => (B.instL sh).lift' (ρ.consN i)
      TrExprS cT.venv cT.lparams (bvCtx ys ++ Mk.vlctx) uiTy
        (.foralls As (.appN (.const types[j].name (VLevel.params cT.lparams.length))
          (VExpr.bvars pfvs.length (k₀ + ys.length + As.length) ++ is))) →
      recArgIdx? stats uiTy = some j →
      (bvCtx (xs.take ys.length) ++ V.vlctx).WF env Us.length →
      TrExprS env Us (bvCtx xs ++ V.vlctx) headE headV →
      env.IsType Us.length (bvCtx (xs.take ys.length) ++ V.vlctx).toCtx
        (.foralls (xs.drop ys.length)
          (.app (.appN headV (is.map fun e => (e.instL sh).lift' (ρ.consN (ys.length + As.length))))
            (.appN (.bvar (ys.length + As.length + p)) (VExpr.bvars (ys.length + As.length) 0)))) →
      TrExprS env Us (bvCtx (xs.take ys.length) ++ V.vlctx)
        (mkRecInfos.mapIHConclusion stats (.fvar fvk) Expr.forallE mkHead uiTy ys.length)
        (.foralls (xs.drop ys.length)
          (.app (.appN headV (is.map fun e => (e.instL sh).lift' (ρ.consN (ys.length + As.length))))
            (.appN (.bvar (ys.length + As.length + p)) (VExpr.bvars (ys.length + As.length) 0)))) := by
  intro uiTy
  induction uiTy with
  | forallE name dom body bi _ ih =>
    intro ys As sh xs htr hrec hΔ hHeadTr hTy
    cases As with
    | nil =>
      generalize hE : VExpr.foralls [] _ = E at htr
      cases htr
      exfalso
      have := congrArg VExpr.appHead hE
      simp [VExpr.foralls, VExpr.appHead, VExpr.appHead_appN] at this
    | cons A As' =>
      cases htr with | forallE _ _ hdom hbody => ?_
      have hxl : xs.length = ys.length + (As'.length + 1) := by simp [xs]
      have hxs_drop : xs.drop ys.length =
          ((A.instL sh).lift' (ρ.consN ys.length)) :: xs.drop (ys.length + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        simp only [xs, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hxs_take : xs.take ys.length =
          ys.zipIdx.map fun (B, i) => (B.instL sh).lift' (ρ.consN i) := by
        rw [← List.map_take, ← List.zipIdx_take', List.take_append_of_le_length (Nat.le_refl _),
          List.take_length]
      have hxs_take1 : xs.take (ys.length + 1) =
          xs.take ys.length ++ [(A.instL sh).lift' (ρ.consN ys.length)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp only [Option.toList_some, xs, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hdom' : TrExprS env Us (bvCtx (xs.take ys.length) ++ V.vlctx) dom
          ((A.instL sh).lift' (ρ.consN ys.length)) := by
        rw [hxs_take] at hΔ ⊢
        exact trExprS_reseat henv hpre hUs hle W ys hΔ hdom
      rw [hxs_drop, VExpr.foralls] at hTy ⊢
      obtain ⟨hAT, hBT⟩ := hTy.forallE_inv henv.ordered
      have hΔ' : (bvCtx (xs.take (ys.length + 1)) ++ V.vlctx).WF env Us.length := by
        rw [hxs_take1, bvCtx_snoc, List.cons_append]
        exact ⟨hΔ, nofun, hAT⟩
      have hxs_eq : ((ys ++ [A]) ++ As').zipIdx.map
          (fun (B, i) => (B.instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ.consN i)) =
          xs := by simp [xs, sh]
      have hbody' : TrExprS cT.venv cT.lparams (bvCtx (ys ++ [A]) ++ Mk.vlctx) body
          (.foralls As' (.appN (.const types[j].name (VLevel.params cT.lparams.length))
            (VExpr.bvars pfvs.length (k₀ + (ys ++ [A]).length + As'.length) ++ is))) := by
        rw [bvCtx_snoc, List.cons_append]
        have heq : k₀ + (ys ++ [A]).length + As'.length = k₀ + ys.length + (A :: As').length := by
          simp; omega
        rw [heq]; exact hbody
      have hrec' : recArgIdx? stats body = some j := hrec
      have hih := ih (ys ++ [A]) As' hbody' hrec'
        (by simpa [hxs_eq] using hΔ')
        (by simpa [hxs_eq] using hHeadTr)
        (by
          simp only [hxs_eq, List.length_append, List.length_singleton]
          rw [hxs_take1, bvCtx_snoc, List.cons_append]
          have heq : ys.length + 1 + As'.length = ys.length + (A :: As').length := by simp; omega
          rw [heq]; exact hBT)
      simp only [hxs_eq, List.length_append, List.length_singleton] at hih
      rw [hxs_take1, bvCtx_snoc, List.cons_append] at hih
      have heq : ys.length + 1 + As'.length = ys.length + (A :: As').length := by simp; omega
      rw [heq] at hih
      simp only [mkRecInfos.mapIHConclusion]
      exact .forallE hAT hBT hdom' hih
  | _ =>
    intro ys As sh xs htr hrec hΔ hHeadTr hTy
    have hleaf : ∀ (t : Expr),
        (∀ n d b bi, t ≠ .forallE n d b bi) →
        TrExprS cT.venv cT.lparams (bvCtx ys ++ Mk.vlctx) t
          (.foralls As (.appN (.const types[j].name (VLevel.params cT.lparams.length))
            (VExpr.bvars pfvs.length (k₀ + ys.length + As.length) ++ is))) →
        isValidIndApp? stats t = some j →
        TrExprS env Us (bvCtx (xs.take ys.length) ++ V.vlctx)
          ((mkHead (getIIndices stats t).1 (getIIndices stats t).2).app
            (mkAppN (.fvar fvk) (Array.ofFn fun i : Fin ys.length => Expr.bvar (ys.length - 1 - i.1))))
          (.foralls (xs.drop ys.length)
            (.app (.appN headV (is.map fun e => (e.instL sh).lift' (ρ.consN (ys.length + As.length))))
              (.appN (.bvar (ys.length + As.length + p)) (VExpr.bvars (ys.length + As.length) 0)))) := by
      intro t _ htr hrec
      obtain ⟨_, hvalI⟩ := isValidIndApp?_some hrec
      obtain ⟨is', -, hEeq, hisTr, -⟩ :=
        validIndApp_tr_shape hLp hpar hlev hind (hPA.bvCtx ys) hvalI hj htr
      cases As with
      | cons A As' =>
        exfalso
        have := congrArg VExpr.appHead hEeq
        simp [VExpr.foralls, VExpr.appHead, VExpr.appHead_appN] at this
      | nil =>
        simp only [VExpr.foralls, List.length_nil, Nat.add_zero] at hEeq hTy ⊢
        have hisEq : is' = is := (List.append_cancel_left (VExpr.appN_const_inj hEeq)).symm
        subst hisEq
        have hxs_eq : xs = ys.zipIdx.map fun (B, i) => (B.instL sh).lift' (ρ.consN i) := by
          simp [xs]
        have hxl : xs.length = ys.length := by rw [hxs_eq]; simp
        have htake : xs.take ys.length = xs := List.take_of_length_le (by omega)
        have hdrop : xs.drop ys.length = [] := List.drop_eq_nil_of_le (by omega)
        rw [htake] at hΔ
        rw [htake, hdrop] at hTy ⊢
        simp only [VExpr.foralls] at hTy ⊢
        have hΓ := hΔ.toCtx
        obtain ⟨_, hTyS⟩ := hTy
        obtain ⟨_, _, hF, ha⟩ := VExpr.WF.app_inv henv.ordered hΓ ⟨_, hTyS⟩
        obtain ⟨hidx1, hidx2⟩ := getIIndices_eq hrec
        have hpsz : stats.params.size = pfvs.length := by
          rw [← Array.length_toList, hpar, List.length_map]
        have hindTr : List.Forall₂ (TrExprS env Us (bvCtx xs ++ V.vlctx))
            (getIIndices stats t).2.toList
            (is'.map fun e => (e.instL sh).lift' (ρ.consN ys.length)) := by
          rw [hidx2, hpsz, List.forall₂_map_right_iff]
          refine Lean4Lean.List.Forall₂.imp (fun _ _ h => ?_) hisTr
          rw [hxs_eq] at hΔ ⊢
          exact trExprS_reseat henv hpre hUs hle W ys hΔ h
        have hfun : TrExprS env Us (bvCtx xs ++ V.vlctx)
            (mkHead (getIIndices stats t).1 (getIIndices stats t).2)
            (.appN headV (is'.map fun e => (e.instL sh).lift' (ρ.consN ys.length))) := by
          rw [hidx1, hHead]
          have := TrExprS.mkAppN_of_wf henv.ordered hΓ hHeadTr hindTr ⟨_, hF⟩
          simpa using this
        obtain ⟨A', hA'⟩ := find?_bvCtx_fvar xs hk
        rw [hxl, Nat.add_comm] at hA'
        have hbvars : List.Forall₂ (TrExprS env Us (bvCtx xs ++ V.vlctx))
            ((List.range ys.length).reverse.map Expr.bvar) (VExpr.bvars ys.length 0) := by
          simp only [VExpr.bvars, Nat.add_zero, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          have : ∀ L : List Nat, (∀ i ∈ L, i < ys.length) → List.Forall₂
              (fun a b => TrExprS env Us (bvCtx xs ++ V.vlctx) (.bvar a) (.bvar b)) L L := by
            intro L hL
            induction L with
            | nil => exact .nil
            | cons i L ihL =>
              obtain ⟨B, hB⟩ := find?_bvCtx_bvar (Δ := V.vlctx) xs (i := i)
                (by rw [hxl]; exact hL i (.head _))
              exact .cons (.bvar hB) (ihL fun m hm => hL m (.tail _ hm))
          exact this _ (by simp)
        have harg : TrExprS env Us (bvCtx xs ++ V.vlctx)
            (mkAppN (.fvar fvk) (Array.ofFn fun i : Fin ys.length => Expr.bvar (ys.length - 1 - i.1)))
            (.appN (.bvar (ys.length + p)) (VExpr.bvars ys.length 0)) := by
          have := TrExprS.mkAppN_of_wf henv.ordered hΓ (.fvar hA') hbvars ⟨_, ha⟩
          rwa [← ofFn_bvar_toList ys.length, Array.toArray_toList] at this
        exact .app hF ha hfun harg
    simp only [mkRecInfos.mapIHConclusion]
    exact hleaf _ (fun _ _ _ _ h => by cases h) htr hrec

/-! ## `loopCtorArgs` verification -/

/-- A recursive field entry produced by `loopCtorArgs`: its position `k`, its fvar `fvs[k]`,
and its instantiated `deepWhnfField` normal form `ndom`. -/
structure RecFieldEntry (cT : VContext) (stats : InductiveStats) (fields : Array Expr)
    (Vs : List VExpr) (fvs : List FVarId) (Mf : TypeChecker.MLCtx)
    (k : Nat) (entry : Expr × Expr) : Prop where
  lt : k < fvs.length
  fv : entry.1 = .fvar (fvs[k]'lt)
  ndom_eq : entry.2 = fields[k]!.instantiateRev ((fvs.take k).map .fvar).toArray
  rec_some : (recArgIdx? stats entry.2).isSome = true

/-- What `loopCtorArgs` maintains while walking `cd.type` (parameters already instantiated and
field head annotations already stripped). No `TypeChecker` calls occur here, so it needs only
an embedding of `cT.venv` into `cb.venv` and a view `N` of `cb`. -/
structure CtorArgsInv (cT : VContext) (pre : List Name)
    (Mp : TypeChecker.MLCtx) (pfvs : List FVarId) (params Vs : List VExpr) (R : VExpr)
    (stats : InductiveStats) (fields : Array Expr) (t₀ : Expr)
    (N₀ : TypeChecker.MLCtx) (N₀fvs : List FVarId) (N₀tys : List VExpr) (ρ₀ : Lift)
    (P : VContext → Prop) (F₀ : List FVarId)
    (t : Expr) (fvs : List FVarId) (ks : List Nat) (u : List (Expr × Expr))
    (Mf : TypeChecker.MLCtx) (hMf : Mf.WF cT.venv cT.lparams) (cb : VContext) : Prop where
  tele : Mf.IsTele (pfvs ++ fvs) (params ++ Vs.take fvs.length)
  base : ∃ hk, Mf.dropN fvs.length hk = Mp
  pred : P cb
  fvars : cb.mlctx.vlctx.fvars = fvs.reverse ++ F₀
  le : fvs.length ≤ Vs.length
  arity : declareConstructors.arity 0 t + fvs.length = Vs.length
  fb : t.forallsBody = t₀.forallsBody
  tr : TrExprS cT.venv cT.lparams (bvCtx (Vs.take fvs.length) ++ Mp.vlctx) t (.foralls (Vs.drop fvs.length) R)
  comp : ∃ N ρN, Ext N cb ρN ∧
    VLCtx.FVLift' (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx N.vlctx 0
      (ρ₀.consN fvs.length) 0 ∧
    N.IsTele (N₀fvs ++ fvs) (N₀tys ++ (Vs.take fvs.length).zipIdx.map fun (A, j) =>
      (A.instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ₀.consN j)) ∧
    ∃ hk, N.dropN fvs.length hk = N₀
  ks_pw : ks.Pairwise (· < ·)
  ks_lt : ∀ k ∈ ks, k < fvs.length
  u_rel : List.Forall₂ (RecFieldEntry cT stats fields Vs fvs Mf) ks u
  ks_iff : ∀ k (hk : k < fvs.length),
    k ∈ ks ↔ (recArgIdx? stats (fields[k]!.instantiateRev ((fvs.take k).map .fvar).toArray)).isSome = true

theorem loopCtorArgs.loop.WF [VEnv.Injective] {cT : VContext} {pre : List Name}
    (hpre : ∀ u ∈ pre, u ∉ cT.lparams)
    {Mp : TypeChecker.MLCtx} {pfvs : List FVarId} {params Vs : List VExpr} {R : VExpr}
    (hMpT : Mp.IsTele pfvs params) {stats : InductiveStats} {fields : Array Expr} {t₀ : Expr}
    {N₀ : TypeChecker.MLCtx} {N₀fvs : List FVarId} {N₀tys : List VExpr} {ρ₀ : Lift}
    {F₀ : List FVarId} {P : VContext → Prop}
    (hP : ∀ cb name ty ty' bi h1 h2, P cb → P (cb.push name ty ty' bi h1 h2))
    (hPV : ∀ cb, P cb → cT.venv ≤ cb.venv ∧ cb.lparams = pre ++ cT.lparams ∧ cb.venv.WF)
    {k : Expr → Array Expr → Array (Expr × Expr) → M α} {Q}
    (H : ∀ t fvs ks u Mf hMf cb,
      CtorArgsInv cT pre Mp pfvs params Vs R stats fields t₀ N₀ N₀fvs N₀tys ρ₀ P F₀
        t fvs ks u Mf hMf cb →
      fvs.length = Vs.length →
      t = t₀.forallsBody →
      WF cb (k (t.instantiateRev (fvs.map .fvar).toArray) (fvs.map .fvar).toArray u.toArray) Q) :
    ∀ fuel t fvs ks u Mf hMf cb,
      CtorArgsInv cT pre Mp pfvs params Vs R stats fields t₀ N₀ N₀fvs N₀tys ρ₀ P F₀
        t fvs ks u Mf hMf cb →
      WF cb (mkRecInfos.loopCtorArgs.loop stats fields k t (fvs.map .fvar).toArray u.toArray fuel) Q := by
  intro fuel
  induction fuel with
  | zero => intros; unfold mkRecInfos.loopCtorArgs.loop; exact .throw
  | succ fuel ih =>
  intro t fvs ks u Mf hMf cb hI
  have henvT : cT.venv.WF := cT.envAt.tr.wf
  have hlenp : pfvs.length = params.length := hMpT.length_eq
  unfold mkRecInfos.loopCtorArgs.loop
  split
  · rename_i name dom body bi
    have har := hI.arity
    simp only [declareConstructors.arity, declareConstructors.arity_succ] at har
    have hn : fvs.length < Vs.length := by omega
    have htr := hI.tr
    rw [List.drop_eq_getElem_cons hn, VExpr.foralls] at htr
    cases htr with | forallE hdomT hbodyT hdom hbody => ?_
    obtain ⟨hCle, hlps, henvB⟩ := hPV cb hI.pred
    obtain ⟨N, ρN, hE, hW, hNT, hNk, hNb⟩ := hI.comp
    obtain ⟨hkbase, hbase⟩ := hI.base
    have hnd : (pfvs ++ fvs).Nodup := by
      have := hMf.tr.wf.fvars_nodup; rw [hI.tele.fvars] at this; exact List.nodup_reverse.1 this
    have hdomInst : TrExprS cT.venv cT.lparams Mf.vlctx (dom.instantiateRev (fvs.map .fvar).toArray)
        Vs[fvs.length] :=
      TrExprS.instantiateTop henvT.ordered fvs.length hI.tele hMf rfl (by simp; omega) hkbase
        (by rw [hbase]; exact hdom)
    have hdomTy : cT.venv.IsType cT.lparams.length Mf.vlctx.toCtx Vs[fvs.length] := by
      have hctx : Mf.vlctx.toCtx = (bvCtx (Vs.take fvs.length) ++ Mp.vlctx).toCtx := by
        rw [hI.tele.toCtx, bvCtx_toCtx, hMpT.toCtx, List.reverse_append]
      rw [hctx]; exact hdomT
    -- lift `hdomInst` and `hdomTy` to `N` and `cb`
    have hdomN : TrExprS cb.venv cb.lparams N.vlctx (dom.instantiateRev (fvs.map .fvar).toArray)
        ((Vs[fvs.length].instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ₀.consN fvs.length)) := by
      have h1 := (hdomInst.lparams_append hpre).mono hCle
      rw [← TypeChecker.MLCtx.vlctx_instL, ← hlps] at h1
      simpa using h1.weakFV' henvB.ordered hW hE.wf.tr.wf
    have hdomNTy : cb.venv.IsType cb.lparams.length N.vlctx.toCtx
        ((Vs[fvs.length].instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ₀.consN fvs.length)) := by
      have hls : ∀ l ∈ VLevel.shift pre.length cT.lparams.length, l.WF cb.lparams.length := by
        rw [hlps]; simpa using VLevel.shift_wf
      obtain ⟨v, hv⟩ := hdomTy
      have h1 := (hv.instL hls).mono hCle
      have W' := hW.toCtx
      rw [TypeChecker.MLCtx.vlctx_instL, VLCtx.instL_toCtx] at W'
      exact ⟨_, h1.weak' henvB.ordered W'⟩
    refine WF.withLocalDecl (hE.trExprS hdomN) (hE.isType hdomNTy) ?_
    have hfrMf : (FVarId.mk cb.ngen.curr) ∉ Mf.vlctx.fvars := fun hm => by
      have h1 : (FVarId.mk cb.ngen.curr) ∈ N.vlctx.fvars :=
        hW.fvars_subset _ (by rw [TypeChecker.MLCtx.vlctx_instL, VLCtx.instL_fvars]; exact hm)
      have h2 := hE.dom h1
      exact cb.ngen.not_reserves_self (cb.reserved _
        ((cb.lctx_eq ▸ cb.mlctx_wf.tr).find?_eq_some.1 (Option.isSome_iff_exists.1 h2)))
    have hMf' : (TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name
        (dom.instantiateRev (fvs.map .fvar).toArray) Vs[fvs.length] bi Mf).WF cT.venv cT.lparams :=
      ⟨hMf, hMf.tr.find?_eq_none.2 hfrMf, hdomInst, hdomTy⟩
    have hE' := hE.push (name := name) (bi := bi) hdomN hdomNTy
    have hW' : VLCtx.FVLift'
        ((TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name (dom.instantiateRev (fvs.map .fvar).toArray)
          Vs[fvs.length] bi Mf).instL (VLevel.shift pre.length cT.lparams.length)).vlctx
        (TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name (dom.instantiateRev (fvs.map .fvar).toArray)
          ((Vs[fvs.length].instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ₀.consN fvs.length))
          bi N).vlctx 0 (ρ₀.consN (fvs.length + 1)) 0 := by
      refine hW.cons_fvar _ (.vlam _) (fun x hx => ?_)
      have := (fvarsIn_iff.1 hdomInst.fvarsIn).1 x hx
      rw [TypeChecker.MLCtx.vlctx_instL]
      simpa [VLCtx.instL_eq_map, VLCtx.fvars] using this
    let ndom := fields[fvs.length]!.instantiateRev (fvs.map .fvar).toArray
    have hsz_bu : (fvs.map Expr.fvar).toArray.size = fvs.length := by simp
    have hndom_eq : fields[(fvs.map Expr.fvar).toArray.size]!.instantiateRev (fvs.map .fvar).toArray =
        ndom := by simp [ndom]
    rw [hndom_eq]
    have htake1 : Vs.take (fvs.length + 1) = Vs.take fvs.length ++ [Vs[fvs.length]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn]; rfl
    have harr1 : (fvs.map Expr.fvar).toArray.push (.fvar ⟨cb.ngen.curr⟩) =
        ((fvs ++ [FVarId.mk cb.ngen.curr]).map Expr.fvar).toArray := by simp
    have hRecShift : ∀ k e, RecFieldEntry cT stats fields Vs fvs Mf k e →
        RecFieldEntry cT stats fields Vs (fvs ++ [FVarId.mk cb.ngen.curr])
          (.vlam ⟨cb.ngen.curr⟩ name (dom.instantiateRev (fvs.map .fvar).toArray)
            Vs[fvs.length] bi Mf) k e := by
      intro k e hr
      refine ⟨by have := hr.lt; simp; omega, ?_, ?_, hr.rec_some⟩
      · rw [List.getElem_append_left hr.lt]; exact hr.fv
      · rw [List.take_append_of_le_length (Nat.le_of_lt hr.lt)]; exact hr.ndom_eq
    have hbase' : ∃ hk', (TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name
        (dom.instantiateRev (fvs.map .fvar).toArray) (Vs[fvs.length]'hn) bi Mf).dropN
        (fvs ++ [FVarId.mk cb.ngen.curr]).length hk' = Mp := by
      have hlen_v : (fvs ++ [FVarId.mk cb.ngen.curr]).length ≤
          (TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name
            (dom.instantiateRev (fvs.map .fvar).toArray) (Vs[fvs.length]'hn) bi Mf).length := by
        simp only [List.length_append, List.length_singleton, TypeChecker.MLCtx.length]; omega
      refine ⟨hlen_v, ?_⟩
      rw [TypeChecker.MLCtx.dropN_congr
        (show (fvs ++ [FVarId.mk cb.ngen.curr]).length = fvs.length + 1 by simp)
        hlen_v (by simp only [TypeChecker.MLCtx.length]; omega)]
      exact hbase
    have hcomp' : ∃ N' ρN', Ext N' (cb.push name (dom.instantiateRev (fvs.map .fvar).toArray) _ bi
        (hE.trExprS hdomN) (hE.isType hdomNTy)) ρN' ∧
      VLCtx.FVLift' ((TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name
        (dom.instantiateRev (fvs.map .fvar).toArray) Vs[fvs.length] bi Mf).instL
          (VLevel.shift pre.length cT.lparams.length)).vlctx N'.vlctx 0
        (ρ₀.consN (fvs ++ [FVarId.mk cb.ngen.curr]).length) 0 ∧
      N'.IsTele (N₀fvs ++ (fvs ++ [FVarId.mk cb.ngen.curr]))
        (N₀tys ++ (Vs.take (fvs ++ [FVarId.mk cb.ngen.curr]).length).zipIdx.map fun (A, j) =>
          (A.instL (VLevel.shift pre.length cT.lparams.length)).lift' (ρ₀.consN j)) ∧
      ∃ hk', N'.dropN (fvs ++ [FVarId.mk cb.ngen.curr]).length hk' = N₀ := by
      refine ⟨_, _, hE', by simpa using hW', ?_, by simp [TypeChecker.MLCtx.length]; omega, ?_⟩
      · have := hNT.vlam (fv := ⟨cb.ngen.curr⟩) (name := name)
          (ty := dom.instantiateRev (fvs.map .fvar).toArray) (bi := bi)
          (ty' := (Vs[fvs.length].instL (VLevel.shift pre.length cT.lparams.length)).lift'
            (ρ₀.consN fvs.length))
        simp only [List.length_append, List.length_singleton, htake1, List.zipIdx_append,
          List.length_take, Nat.min_eq_left (Nat.le_of_lt hn), List.map_append]
        simpa [List.append_assoc] using this
      · rw [TypeChecker.MLCtx.dropN_congr
          (show (fvs ++ [FVarId.mk cb.ngen.curr]).length = fvs.length + 1 by simp)
          _ (by simp [TypeChecker.MLCtx.length]; omega)]
        exact hNb
    have hbodyTr : TrExprS cT.venv cT.lparams
        (bvCtx (Vs.take (fvs ++ [FVarId.mk cb.ngen.curr]).length) ++ Mp.vlctx) body
        (.foralls (Vs.drop (fvs ++ [FVarId.mk cb.ngen.curr]).length) R) := by
      simp only [List.length_append, List.length_singleton, htake1, bvCtx_snoc, List.cons_append]
      exact hbody
    have htele' : (TypeChecker.MLCtx.vlam ⟨cb.ngen.curr⟩ name
        (dom.instantiateRev (fvs.map .fvar).toArray) Vs[fvs.length] bi Mf).IsTele
        (pfvs ++ (fvs ++ [FVarId.mk cb.ngen.curr]))
        (params ++ Vs.take (fvs ++ [FVarId.mk cb.ngen.curr]).length) := by
      simp only [List.length_append, List.length_singleton, htake1]
      simpa only [List.append_assoc] using hI.tele.vlam
    have hfvars' : (cb.push name (dom.instantiateRev (fvs.map .fvar).toArray) _ bi
        (hE.trExprS hdomN) (hE.isType hdomNTy)).mlctx.vlctx.fvars =
        (fvs ++ [FVarId.mk cb.ngen.curr]).reverse ++ F₀ := by
      show VLCtx.fvars (_ :: cb.mlctx.vlctx) = _
      simp [VLCtx.fvars_cons_some, hI.fvars]
    by_cases hrec : (recArgIdx? stats ndom).isSome = true
    · simp only [hrec, ↓reduceIte]
      have harr2 : u.toArray.push (Expr.fvar (FVarId.mk cb.ngen.curr), ndom) =
          (u ++ [(Expr.fvar (FVarId.mk cb.ngen.curr), ndom)]).toArray := by simp
      rw [harr1, harr2]
      refine ih body (fvs ++ [FVarId.mk cb.ngen.curr]) (ks ++ [fvs.length])
        (u ++ [(Expr.fvar (FVarId.mk cb.ngen.curr), ndom)]) _ hMf' _
        { tele := htele'
          base := hbase'
          pred := hP _ _ _ _ _ _ _ hI.pred
          fvars := hfvars'
          le := by simp; omega
          arity := by simp; omega
          fb := hI.fb
          tr := hbodyTr
          comp := hcomp'
          ks_pw := List.pairwise_append.2 ⟨hI.ks_pw, by simp, fun a ha b hb => by
            simp at hb; subst hb; exact hI.ks_lt a ha⟩
          ks_lt := fun k hk => by
            rcases List.mem_append.1 hk with hk | hk
            · have := hI.ks_lt k hk; simp; omega
            · simp at hk; subst hk; simp
          u_rel := (Lean4Lean.List.Forall₂.append_of_left
            (Lean4Lean.List.Forall₂.length_eq hI.u_rel)).2
            ⟨Lean4Lean.List.Forall₂.imp hRecShift hI.u_rel,
             .cons ⟨by simp, by simp, by simp [ndom], hrec⟩ .nil⟩
          ks_iff := fun k hk => by
            simp only [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_or_ge k fvs.length with hlt | hge
            · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
              simp only [List.mem_append, List.mem_singleton, show k ≠ fvs.length by omega, or_false]
              exact hI.ks_iff k hlt
            · obtain rfl : k = fvs.length := by omega
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              exact ⟨fun _ => hrec, fun _ => List.mem_append_right _ (.head _)⟩ }
    · simp only [hrec, ↓reduceIte]
      rw [harr1]
      refine ih body (fvs ++ [FVarId.mk cb.ngen.curr]) ks u _ hMf' _
        { tele := htele'
          base := hbase'
          pred := hP _ _ _ _ _ _ _ hI.pred
          fvars := hfvars'
          le := by simp; omega
          arity := by simp; omega
          fb := hI.fb
          tr := hbodyTr
          comp := hcomp'
          ks_pw := hI.ks_pw
          ks_lt := fun k hk => by have := hI.ks_lt k hk; simp; omega
          u_rel := Lean4Lean.List.Forall₂.imp hRecShift hI.u_rel
          ks_iff := fun k hk => by
            simp only [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_or_ge k fvs.length with hlt | hge
            · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
              exact hI.ks_iff k hlt
            · obtain rfl : k = fvs.length := by omega
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              constructor
              · intro hm; exact absurd (hI.ks_lt _ hm) (Nat.lt_irrefl _)
              · intro hr; exact absurd hr hrec }
  · rename_i hnf
    have har := hI.arity
    have h0 : declareConstructors.arity 0 t = 0 := by
      cases t with
      | forallE => exact (hnf _ _ _ _ rfl).elim
      | _ => simp [declareConstructors.arity]
    have hfb : t = t₀.forallsBody := by
      rw [← hI.fb]
      cases t with
      | forallE => exact (hnf _ _ _ _ rfl).elim
      | _ => rfl
    rw [h0] at har
    exact H t fvs ks u Mf hMf cb hI (by omega) hfb

theorem loopCtorArgs.WF [VEnv.Injective] {cT : VContext} {pre : List Name}
    (hpre : ∀ u ∈ pre, u ∉ cT.lparams)
    {Mp : TypeChecker.MLCtx} {hMp : Mp.WF cT.venv cT.lparams}
    {pfvs : List FVarId} {params Vs : List VExpr} {R : VExpr}
    (hMpT : Mp.IsTele pfvs params) {stats : InductiveStats} {cd : CtorData}
    (har : declareConstructors.arity 0 cd.type = Vs.length)
    (htr : TrExprS cT.venv cT.lparams Mp.vlctx cd.type (.foralls Vs R))
    {N₀ : TypeChecker.MLCtx} {N₀fvs : List FVarId} {N₀tys : List VExpr} {ρ₀ ρN₀ : Lift}
    {cb : VContext} (hE₀ : Ext N₀ cb ρN₀)
    (hW₀ : VLCtx.FVLift' (Mp.instL (VLevel.shift pre.length cT.lparams.length)).vlctx N₀.vlctx 0 ρ₀ 0)
    (hN₀T : N₀.IsTele N₀fvs N₀tys)
    {P : VContext → Prop}
    (hP : ∀ cb name ty ty' bi h1 h2, P cb → P (cb.push name ty ty' bi h1 h2))
    (hPV : ∀ cb, P cb → cT.venv ≤ cb.venv ∧ cb.lparams = pre ++ cT.lparams ∧ cb.venv.WF)
    (hPcb : P cb)
    {k : Expr → Array Expr → Array (Expr × Expr) → M α} {Q}
    (H : ∀ t fvs ks u Mf hMf cb',
      CtorArgsInv cT pre Mp pfvs params Vs R stats cd.fields cd.type N₀ N₀fvs N₀tys ρ₀ P
        cb.mlctx.vlctx.fvars t fvs ks u Mf hMf cb' →
      fvs.length = Vs.length →
      t = cd.type.forallsBody →
      WF cb' (k (t.instantiateRev (fvs.map .fvar).toArray) (fvs.map .fvar).toArray u.toArray) Q) :
    WF cb (mkRecInfos.loopCtorArgs stats cd.fields cd.type k) Q := by
  unfold mkRecInfos.loopCtorArgs
  refine WF.bind (Q := (· = cb.toContext)) (fun _ h => by cases h; rfl) fun ctx hctx => ?_
  subst hctx
  exact loopCtorArgs.loop.WF hpre hMpT hP hPV H _ cd.type [] [] [] Mp hMp cb
    { tele := by simpa using hMpT
      base := ⟨Nat.zero_le _, rfl⟩
      pred := hPcb
      fvars := by simp
      le := Nat.zero_le _
      arity := by simpa using har
      fb := rfl
      tr := by simpa using htr
      comp := ⟨N₀, ρN₀, hE₀, hW₀, by simpa using hN₀T, ⟨Nat.zero_le _, rfl⟩⟩
      ks_pw := .nil
      ks_lt := nofun
      u_rel := .nil
      ks_iff := fun _ h => by simp at h }

end AddInductive

/-! ## `VInductDecl.only`, `BlockFacts`, and `CtorFacts` -/

namespace VInductDecl
open VExpr

/-- `d` with its `j`th type's constructors replaced by `c` alone, and the other types' by none:
what typing a single constructor's minor premise depends on. -/
def only (d : VInductDecl) (j : Nat) (c : VConstructor) : VInductDecl :=
  { d with types := d.types.zipIdx.map fun (T, i) => { T with ctors := if i = j then [c] else [] } }

@[simp] theorem only_params (d : VInductDecl) (j c) : (d.only j c).params = d.params := rfl
@[simp] theorem only_level (d : VInductDecl) (j c) : (d.only j c).level = d.level := rfl
@[simp] theorem only_uvars (d : VInductDecl) (j c) : (d.only j c).uvars = d.uvars := rfl
@[simp] theorem only_types_length (d : VInductDecl) (j c) :
    (d.only j c).types.length = d.types.length := by simp [only]

theorem only_types_getElem? (d : VInductDecl) (j c) (t : Nat) :
    (d.only j c).types[t]? =
      d.types[t]?.map fun T => { T with ctors := if t = j then [c] else [] } := by
  simp only [only, List.getElem?_map, List.getElem?_zipIdx]
  cases d.types[t]? <;> simp

@[simp] theorem only_allTypes_length (d : VInductDecl) (j c) :
    (d.only j c).allTypes.length = d.allTypes.length := by simp [allTypes, only]

/-- `only` changes a type's constructors and nothing else. -/
theorem only_allTypes_getElem? (d : VInductDecl) (j c) (t : Nat) :
    (d.only j c).allTypes[t]?.map (fun T => (T.name, T.indices, T.nested)) =
      d.allTypes[t]?.map (fun T => (T.name, T.indices, T.nested)) := by
  by_cases ht : t < d.types.length
  · rw [allTypes, allTypes, List.getElem?_append_left (by simpa using ht),
      List.getElem?_append_left ht, only_types_getElem?]
    cases d.types[t]? <;> simp
  · rw [allTypes, allTypes, List.getElem?_append_right (by simpa using ht),
      List.getElem?_append_right (by omega), only_types_length]
    rfl

theorem only_allTypes_getElem (d : VInductDecl) (j c) (t : Nat)
    (h : t < (d.only j c).allTypes.length) :
    ((d.only j c).allTypes[t].name, (d.only j c).allTypes[t].indices,
      (d.only j c).allTypes[t].nested) =
    ((d.allTypes[t]'(by simpa using h)).name, (d.allTypes[t]'(by simpa using h)).indices,
      (d.allTypes[t]'(by simpa using h)).nested) := by
  have := only_allTypes_getElem? d j c t
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by simpa using h)] at this
  simpa using this

theorem motiveType_congr {d d' : VInductDecl} (hp : d.params.length = d'.params.length)
    {ls v i} {T T' : VInductiveType} (e1 : T.name = T'.name) (e2 : T.indices = T'.indices)
    (e3 : T.nested = T'.nested) : d.motiveType ls v i T = d'.motiveType ls v i T' := by
  simp only [motiveType, VInductiveType.typeApp, e1, e2, e3, hp]

theorem only_motiveTypes (d : VInductDecl) (j c ls v) :
    (d.only j c).motiveTypes ls v = d.motiveTypes ls v := by
  apply List.ext_getElem (by simp [motiveTypes]) fun i h1 h2 => ?_
  simp only [motiveTypes, List.getElem_map, List.getElem_zipIdx]
  have := only_allTypes_getElem d j c i (by simpa [motiveTypes] using h1)
  simp only [Prod.mk.injEq] at this
  obtain ⟨e1, e2, e3⟩ := this
  exact motiveType_congr rfl e1 e2 e3

theorem only_ctorAppAt (d : VInductDecl) (j c) :
    (d.only j c).ctorAppAt = d.ctorAppAt := by
  funext j' c' ls ps fs
  have := only_allTypes_getElem? d j c j'
  simp only [ctorAppAt, List.getOpt_eq_getElem?]
  cases h1 : (d.only j c).allTypes[j']? <;> cases h2 : d.allTypes[j']? <;>
    rw [h1, h2] at this <;> simp at this <;>
    first | rfl | (simp only [Option.getD_some]; unfold VInductiveType.ctorApp; rw [this.2.2])

theorem ctorAppAt_of_none {d : VInductDecl} {j : Nat} {T : VInductiveType}
    (h : d.allTypes[j]? = some T) (hno : T.nested = none) (c ls ps fs) :
    d.ctorAppAt j c ls ps fs = .appN (.const c.name ls) (ps ++ fs) := by
  simp [ctorAppAt, List.getOpt_eq_getElem?, h, VInductiveType.ctorApp_of_none hno]

theorem recName_of_types {d : VInductDecl} {t : Nat} {T : VInductiveType}
    (h : d.types[t]? = some T) : d.recName t = Lean.mkRecName T.name := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 h; simp [recName, hlt]

/-- In a block without nested occurrences, a constructor applied as `ctorAppAt` applies it is its
constant applied to the parameters and fields. -/
theorem ctorAppAt_flat {d : VInductDecl} (hno : ∀ T ∈ d.allTypes, T.nested = none) (j c ls ps fs) :
    d.ctorAppAt j c ls ps fs = .appN (.const c.name ls) (ps ++ fs) := by
  cases h : d.allTypes[j]? with
  | none => simp [ctorAppAt, List.getOpt_eq_getElem?, h, VInductiveType.ctorApp]; rfl
  | some T => exact ctorAppAt_of_none h (hno T (List.mem_of_getElem? h)) c ls ps fs

/-- The facts the recursor is built from, for a block without nested occurrences, from their
statements for its own types and constructors as constants. -/
theorem RecFacts.of_flat {d : VInductDecl} {env : VEnv} {U : Nat} {ls : List VLevel}
    (haux : d.aux = []) (hnone : ∀ T ∈ d.types, T.nested = none)
    (henv : env.WF) (hP : env.IsTele U [] (d.params.map (·.instL ls)))
    (hI : ∀ {t : Nat} {T : VInductiveType}, d.types[t]? = some T →
      env.IsTele U (d.params.map (·.instL ls)).reverse (T.indices.map (·.instL ls)))
    (hT : ∀ {t : Nat} {T : VInductiveType}, d.types[t]? = some T →
      env.HasType U [] (.const T.name ls)
        (.foralls (d.params.map (·.instL ls) ++ T.indices.map (·.instL ls))
          (.sort (d.level.inst ls))))
    (hF : ∀ {j : Nat} {c : VConstructor}, (j, c) ∈ d.ctors →
      env.IsTele U (d.params.map (·.instL ls)).reverse (c.fields.map (·.type.instL ls)))
    (hC : ∀ {j : Nat} {c : VConstructor} {T : VInductiveType}, (j, c) ∈ d.ctors →
      d.types[j]? = some T → c.indices.length = T.indices.length ∧
      env.HasType U [] (.const c.name ls)
        (.foralls (d.params.map (·.instL ls) ++ c.fields.map (·.type.instL ls))
          (.appN (.const T.name ls)
            (bvars d.params.length c.fields.length ++ c.indices.map (·.instL ls)))))
    (hR : ∀ {j : Nat} {c : VConstructor} {k : Nat} {f : VField} {ra : VRecArg}, (j, c) ∈ d.ctors →
      c.fields[k]? = some f → f.recArg = some ra →
      ∃ T, d.types[ra.typeIdx]? = some T ∧ ra.indices.length = T.indices.length ∧
      env.IsDefEqU U (((c.fields.take k).map (·.type.instL ls)).reverse ++
          (d.params.map (·.instL ls)).reverse)
        (f.type.instL ls)
        (.foralls (ra.binders.map (·.instL ls)) (.appN (.const T.name ls)
          (bvars d.params.length (k + ra.binders.length) ++ ra.indices.map (·.instL ls))))) :
    d.RecFacts env U ls :=
  have hall : d.allTypes = d.types := allTypes_of_aux haux
  have hallC : d.allCtors = d.ctors := allCtors_of_aux haux
  { wf := henv
    params := hP
    indices := fun h => hI (hall ▸ h)
    type := hT
    fields := fun h => hF (hallC ▸ h)
    ctor := hC
    recArg := fun {j c k f ra} h hk hra => by
      rw [hallC] at h
      obtain ⟨T', h1, h2, h3⟩ := hR h hk hra
      refine ⟨T', hall ▸ h1, h2, ?_⟩
      rw [VInductiveType.typeApp_of_none (hnone T' (List.mem_of_getElem? h1))]
      exact h3
    typeHead := fun {t T'} h => by
      rw [hall] at h
      rw [VInductiveType.typeHead_of_none (hnone T' (List.mem_of_getElem? h))]
      simpa using VEnv.HasType.appN_params henv.ordered hP (hT h)
    ctorHead := fun {j' c' T'} h hT' => by
      rw [hallC] at h; rw [hall] at hT'
      have hno := hnone T' (List.mem_of_getElem? hT')
      refine ⟨(hC h hT').1, ?_⟩
      rw [VInductiveType.ctorHead_of_none hno, VInductiveType.typeApp_of_none hno]
      simpa using VEnv.HasType.appN_params henv.ordered hP (hC h hT').2 }

theorem only_minorType (d : VInductDecl) (j c ls q j' c') :
    (d.only j c).minorType ls q j' c' = d.minorType ls q j' c' := by
  simp only [minorType, only_params, only_allTypes_length, only_ctorAppAt]

theorem mem_only_ctors {d : VInductDecl} {j : Nat} {c : VConstructor} {j' c'}
    (h : (j', c') ∈ (d.only j c).ctors) : j' = j ∧ c' = c := by
  rw [mem_ctors_iff, only_types_getElem?] at h
  obtain ⟨_, hT, hc⟩ := h
  obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.1 hT
  dsimp only at hc
  split at hc
  · simp at hc; exact ⟨by assumption, hc⟩
  · simp at hc

theorem mem_only_ctors_self {d : VInductDecl} {j : Nat} {c : VConstructor} {T}
    (hj : d.types[j]? = some T) : (j, c) ∈ (d.only j c).ctors := by
  rw [mem_ctors_iff]
  exact ⟨_, by rw [only_types_getElem?, hj]; rfl, by simp⟩

@[simp] theorem only_aux (d : VInductDecl) (j c) : (d.only j c).aux = d.aux := rfl

theorem only_nested {d : VInductDecl} (hn : ∀ T ∈ d.types, T.nested = none) (j c) :
    ∀ T ∈ (d.only j c).types, T.nested = none := by
  intro T hT
  obtain ⟨⟨T', i⟩, hT', rfl⟩ := List.mem_map.1 hT
  exact hn T' (List.fst_mem_of_mem_zipIdx hT')

theorem only_recFacts {d : VInductDecl} {env : VEnv} {U : Nat} {ls : List VLevel}
    {j : Nat} {c : VConstructor} {T : VInductiveType} (hj : d.types[j]? = some T)
    (haux : d.aux = []) (hnone : ∀ T ∈ d.types, T.nested = none)
    (henv : env.WF) (hP : env.IsTele U [] (d.params.map (·.instL ls)))
    (hI : ∀ {t : Nat} {T : VInductiveType}, d.types[t]? = some T →
      env.IsTele U (d.params.map (·.instL ls)).reverse (T.indices.map (·.instL ls)))
    (hT : ∀ {t : Nat} {T : VInductiveType}, d.types[t]? = some T →
      env.HasType U [] (.const T.name ls)
        (.foralls (d.params.map (·.instL ls) ++ T.indices.map (·.instL ls))
          (.sort (d.level.inst ls))))
    (hF : env.IsTele U (d.params.map (·.instL ls)).reverse (c.fields.map (·.type.instL ls)))
    (hC : c.indices.length = T.indices.length ∧
      env.HasType U [] (.const c.name ls)
        (.foralls (d.params.map (·.instL ls) ++ c.fields.map (·.type.instL ls))
          (.appN (.const T.name ls)
            (bvars d.params.length c.fields.length ++ c.indices.map (·.instL ls)))))
    (hR : ∀ {k : Nat} {f : VField} {ra : VRecArg}, c.fields[k]? = some f → f.recArg = some ra →
      ∃ T, d.types[ra.typeIdx]? = some T ∧ ra.indices.length = T.indices.length ∧
      env.IsDefEqU U (((c.fields.take k).map (·.type.instL ls)).reverse ++
          (d.params.map (·.instL ls)).reverse)
        (f.type.instL ls)
        (.foralls (ra.binders.map (·.instL ls)) (.appN (.const T.name ls)
          (bvars d.params.length (k + ra.binders.length) ++ ra.indices.map (·.instL ls))))) :
    (d.only j c).RecFacts env U ls :=
  have hall : (d.only j c).allTypes = (d.only j c).types := allTypes_of_aux haux
  have hallC : (d.only j c).allCtors = (d.only j c).ctors := allCtors_of_aux haux
  have hn' := only_nested hnone j c
  have hctor {j' : Nat} {c' : VConstructor} {T' : VInductiveType} (h : (j', c') ∈ (d.only j c).ctors)
      (hT' : (d.only j c).types[j']? = some T') :
      c'.indices.length = T'.indices.length ∧
      env.HasType U [] (.const c'.name ls)
        (.foralls (d.params.map (·.instL ls) ++ c'.fields.map (·.type.instL ls))
          (.appN (.const T'.name ls)
            (bvars d.params.length c'.fields.length ++ c'.indices.map (·.instL ls)))) := by
    obtain ⟨rfl, rfl⟩ := mem_only_ctors h
    rw [only_types_getElem?, hj] at hT'; cases hT'; exact hC
  have htype {t : Nat} {T' : VInductiveType} (h : (d.only j c).types[t]? = some T') :
      env.HasType U [] (.const T'.name ls)
        (.foralls (d.params.map (·.instL ls) ++ T'.indices.map (·.instL ls))
          (.sort (d.level.inst ls))) := by
    rw [only_types_getElem?] at h
    obtain ⟨T'', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hT (T := T'') h1
  { wf := henv
    params := hP
    indices := fun {t T'} h => by
      rw [hall, only_types_getElem?] at h
      obtain ⟨T'', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hI (T := T'') h1
    type := htype
    fields := fun {j' c'} h => by
      rw [hallC] at h; obtain ⟨rfl, rfl⟩ := mem_only_ctors h; exact hF
    ctor := hctor
    recArg := fun {j' c' k f ra} h hk hra => by
      rw [hallC] at h
      obtain ⟨rfl, rfl⟩ := mem_only_ctors h
      obtain ⟨T', h1, h2, h3⟩ := hR hk hra
      refine ⟨{ T' with ctors := if ra.typeIdx = j' then [c'] else [] },
        by rw [hall, only_types_getElem?, h1]; rfl, h2, ?_⟩
      rw [VInductiveType.typeApp_of_none (by exact hnone T' (List.mem_of_getElem? h1))]
      exact h3
    typeHead := fun {t T'} h => by
      rw [hall] at h
      rw [VInductiveType.typeHead_of_none (hn' T' (List.mem_of_getElem? h))]
      simpa using VEnv.HasType.appN_params henv.ordered hP (htype h)
    ctorHead := fun {j' c' T'} h hT' => by
      rw [hallC] at h; rw [hall] at hT'
      have hno := hn' T' (List.mem_of_getElem? hT')
      refine ⟨(hctor h hT').1, ?_⟩
      rw [VInductiveType.ctorHead_of_none hno, VInductiveType.typeApp_of_none hno]
      simpa using VEnv.HasType.appN_params henv.ordered hP (hctor h hT').2 }

/-- What the recursor's binders before the minor premises are typed from: the parameters, and each
type at its index telescope. -/
structure BlockFacts (d : VInductDecl) (env : VEnv) (U : Nat) (ls : List VLevel) : Prop where
  wf : env.WF
  params : env.IsTele U [] (d.params.map (·.instL ls))
  indices : ∀ {t : Nat} {T : VInductiveType}, d.types[t]? = some T →
    env.IsTele U (d.params.map (·.instL ls)).reverse (T.indices.map (·.instL ls))
  type : ∀ {t : Nat} {T : VInductiveType}, d.types[t]? = some T →
    env.HasType U [] (.const T.name ls)
      (.foralls (d.params.map (·.instL ls) ++ T.indices.map (·.instL ls))
        (.sort (d.level.inst ls)))
  aux : d.aux = []
  nested : ∀ T ∈ d.types, T.nested = none

/-- What a constructor's minor premise is typed from: its fields, its type, and the views of its
recursive fields. -/
structure CtorFacts (d : VInductDecl) (env : VEnv) (U : Nat) (ls : List VLevel) (j : Nat)
    (c : VConstructor) : Prop where
  fields : env.IsTele U (d.params.map (·.instL ls)).reverse (c.fields.map (·.type.instL ls))
  ctor : ∃ T, d.types[j]? = some T ∧ c.indices.length = T.indices.length ∧
    env.HasType U [] (.const c.name ls)
      (.foralls (d.params.map (·.instL ls) ++ c.fields.map (·.type.instL ls))
        (.appN (.const T.name ls)
          (bvars d.params.length c.fields.length ++ c.indices.map (·.instL ls))))
  recArg : ∀ {k : Nat} {f : VField} {ra : VRecArg}, c.fields[k]? = some f →
    f.recArg = some ra →
    ∃ T, d.types[ra.typeIdx]? = some T ∧ ra.indices.length = T.indices.length ∧
    env.IsDefEqU U (((c.fields.take k).map (·.type.instL ls)).reverse ++
        (d.params.map (·.instL ls)).reverse)
      (f.type.instL ls)
      (.foralls (ra.binders.map (·.instL ls)) (.appN (.const T.name ls)
        (bvars d.params.length (k + ra.binders.length) ++ ra.indices.map (·.instL ls))))

theorem BlockFacts.only {d : VInductDecl} {env : VEnv} {U : Nat} {ls : List VLevel} {j : Nat}
    {c : VConstructor} (hB : d.BlockFacts env U ls) (hC : d.CtorFacts env U ls j c) :
    (d.only j c).RecFacts env U ls := by
  obtain ⟨T, hj, hC1, hC2⟩ := hC.ctor
  exact only_recFacts hj hB.aux hB.nested hB.wf hB.params hB.indices hB.type hC.fields ⟨hC1, hC2⟩
    hC.recArg

end VInductDecl

/-! ## `VConstructor.setRecArg` -/

/-- `c` with its `k`th field seen as recursive, through the view `ra`. -/
def VConstructor.setRecArg (c : VConstructor) (k : Nat) (ra : VRecArg) : VConstructor :=
  { c with fields := c.fields.modify k fun f => { f with recArg := some ra } }

theorem VConstructor.setRecArg_types (c : VConstructor) (k ra) :
    (c.setRecArg k ra).fields.map (·.type) = c.fields.map (·.type) := by
  apply List.ext_getElem? fun i => ?_
  simp only [setRecArg, List.getElem?_map, List.getElem?_modify]
  split <;> cases c.fields[i]? <;> rfl

theorem VConstructor.setRecArg_length (c : VConstructor) (k ra) :
    (c.setRecArg k ra).fields.length = c.fields.length := by simp [setRecArg]

theorem VConstructor.setRecArg_getElem? (c : VConstructor) (k ra) (i : Nat) :
    (c.setRecArg k ra).fields[i]? =
      if k = i then c.fields[i]?.map ({ · with recArg := some ra }) else c.fields[i]? := by
  simp only [setRecArg, List.getElem?_modify]
  split <;> cases c.fields[i]? <;> rfl

theorem VConstructor.map_type_instL_setRecArg (c : VConstructor) (k ra) (ls : List VLevel) :
    (c.setRecArg k ra).fields.map (·.type.instL ls) = c.fields.map (·.type.instL ls) := by
  have := congrArg (List.map (VExpr.instL ls)) (c.setRecArg_types k ra)
  simpa [List.map_map, Function.comp_def] using this

theorem VInductDecl.CtorFacts.setRecArg {d : VInductDecl} {env : VEnv} {U : Nat}
    {ls : List VLevel} {j : Nat} {c : VConstructor} (H : d.CtorFacts env U ls j c)
    {k : Nat} {f : VField} (hk : c.fields[k]? = some f) {ra : VRecArg}
    (hra : ∃ T, d.types[ra.typeIdx]? = some T ∧ ra.indices.length = T.indices.length ∧
      env.IsDefEqU U (((c.fields.take k).map (·.type.instL ls)).reverse ++
          (d.params.map (·.instL ls)).reverse)
        (f.type.instL ls)
        (.foralls (ra.binders.map (·.instL ls)) (.appN (.const T.name ls)
          (VExpr.bvars d.params.length (k + ra.binders.length) ++
            ra.indices.map (·.instL ls))))) :
    d.CtorFacts env U ls j (c.setRecArg k ra) where
  fields := by rw [c.map_type_instL_setRecArg]; exact H.fields
  ctor := by
    rw [c.map_type_instL_setRecArg, c.setRecArg_length]; exact H.ctor
  recArg {k' f' ra'} hk' hra' := by
    have htake : ((c.setRecArg k ra).fields.take k').map (·.type.instL ls) =
        (c.fields.take k').map (·.type.instL ls) := by
      have := congrArg (List.take k') (c.map_type_instL_setRecArg k ra ls)
      simpa [List.map_take] using this
    rw [htake]
    rw [VConstructor.setRecArg_getElem?] at hk'
    split at hk'
    · subst k'
      rw [hk] at hk'; cases hk'; cases hra'; exact hra
    · exact H.recArg hk' hra'

theorem List.modify_append_cons {α} (A B : List α) (x : α) (g : α → α) :
    (A ++ x :: B).modify A.length g = A ++ g x :: B := by
  apply List.ext_getElem?; intro n
  rw [List.getElem?_modify]
  split
  · subst n; simp
  · rename_i h
    rcases Nat.lt_or_ge n A.length with h1 | h1
    · simp [List.getElem?_append_left h1]
    · rw [List.getElem?_append_right h1, List.getElem?_append_right h1]
      obtain ⟨m, hm⟩ : ∃ m, n - A.length = m + 1 := ⟨n - A.length - 1, by omega⟩
      rw [hm]; simp

theorem VConstructor.recFields_setRecArg {c : VConstructor} {k : Nat} (hk : k < c.fields.length)
    (hnone : c.fields[k].recArg = none) (hlt : ∀ p ∈ c.recFields, p.1 < k) (ra : VRecArg) :
    (c.setRecArg k ra).recFields = c.recFields ++ [(k, ra)] := by
  obtain ⟨A, f, B, hAB, hA⟩ : ∃ A f B, c.fields = A ++ f :: B ∧ A.length = k :=
    ⟨c.fields.take k, c.fields[k], c.fields.drop (k + 1), by simp, by simp; omega⟩
  have hf : c.fields[k] = f := by simp [hAB, ← hA]
  rw [hf] at hnone
  have hmod : (c.setRecArg k ra).fields = A ++ { f with recArg := some ra } :: B := by
    simp only [setRecArg, hAB, ← hA]
    exact List.modify_append_cons A B f _
  have hB : (B.zipIdx (k + 1)).filterMap
      (fun x => Option.map (fun y => (x.snd, y)) x.fst.recArg) = [] := by
    rw [List.filterMap_eq_nil_iff]
    rintro ⟨f', k'⟩ hm
    cases hr : f'.recArg with
    | none => simp
    | some ra' =>
      exfalso
      have hm' : ((k', ra') : Nat × VRecArg) ∈ c.recFields := by
        simp only [recFields, List.mem_filterMap, hAB, List.zipIdx_append, List.zipIdx_cons]
        refine ⟨(f', k'), ?_, by simp [hr]⟩
        simp only [List.mem_append, List.mem_cons, Nat.zero_add, hA]
        exact .inr (.inr hm)
      have := hlt _ hm'
      have := (List.mem_zipIdx hm).1
      omega
  simp only [recFields, hmod, hAB, List.zipIdx_append, List.zipIdx_cons, List.filterMap_append,
    List.filterMap_cons, hA, hnone, Option.map_none]
  simp only [Option.map_some, Nat.zero_add] at hB ⊢
  rw [hB]; simp

namespace AddInductive

/-! ## Inductive hypotheses (`loopU`) -/

/-- The top variables of a telescope context translate to the variables they are. -/
theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.top_tr {env : VEnv} {Us : List Name}
    {m : TypeChecker.MLCtx} {fvs₁ fvs₂ : List FVarId} {tys : List VExpr}
    (h : m.IsTele (fvs₁ ++ fvs₂) tys) (hnd : (fvs₁ ++ fvs₂).Nodup) :
    List.Forall₂ (TrExprS env Us m.vlctx) (fvs₂.map .fvar) (VExpr.bvars fvs₂.length 0) := by
  have := h.fvars_tr (env := env) (Us := Us) hnd
  rw [List.map_append, List.length_append, ← VExpr.bvars_append] at this
  exact List.Forall₂.drop_append (by simp [VExpr.bvars]) this

/-- Stripping leaves an application of a variable alone. -/
theorem stripAnnotations_fvar_head {env : Environment} {e : Expr} {fv : FVarId}
    (hfn : e.getAppFn = .fvar fv) : stripAnnotations env e = .ok e := by
  unfold stripAnnotations
  split <;> first | (simp [Expr.getAppFn] at hfn) | rfl

theorem consumeTypeAnnotations_of_strip {c : VContext} {e : Expr}
    (h : stripAnnotations c.env e = .ok e) : WF c (consumeTypeAnnotations e) (· = e) := by
  intro a ha; change stripAnnotations _ _ = _ at ha; rw [h] at ha; cases ha; rfl

/-- Closing a telescope context's top variables over something stripping does not change leaves
something stripping does not change. -/
theorem stripAnnotations_mkForall {env : Environment} : ∀ (n : Nat) {m : TypeChecker.MLCtx}
    {fvs : List FVarId} {tys : List VExpr}, m.IsTele fvs tys → ∀ hk {e : Expr},
    stripAnnotations env e = .ok e → stripAnnotations env (m.mkForall n hk e) = .ok (m.mkForall n hk e)
  | 0, _, _, _, _, _, _, he => he
  | n + 1, m, fvs, tys, h, hk, e, _ => by
    cases h with
    | nil => simp [TypeChecker.MLCtx.length] at hk
    | vlam h =>
      obtain ⟨_, _, _, _, he⟩ := TypeChecker.MLCtx.mkForall_forallE n h
        (Nat.le_of_succ_le_succ hk) _ _ _ _
      simp only [TypeChecker.MLCtx.mkForall]
      rw [he]; exact stripAnnotations_forallE

/-- The `k`th field's view `ra`, as `VInductDecl.RecArgWF` states it, over parameters `params`
and fields `ftys`. -/
def _root_.Lean4Lean.VInductDecl.RecArgAt (d : VInductDecl) (env : VEnv) (U : Nat)
    (params ftys : List VExpr) (k : Nat) (fty : VExpr) (ra : VRecArg) : Prop :=
  ∃ T, d.types[ra.typeIdx]? = some T ∧ ra.indices.length = T.indices.length ∧
    env.IsDefEqU U ((ftys.take k).reverse ++ params.reverse) fty
      (.foralls ra.binders (.appN (.const T.name (VLevel.params U))
        (VExpr.bvars params.length (k + ra.binders.length) ++ ra.indices))) ∧
    ra.binders.all (!·.mentions d.names) ∧ ra.indices.all (!·.mentions d.names)

/-- An inductive hypothesis' type in a minor premise, as `minorType` states it: over the views of
the `k`th field's binders, the motive of its type applied to the view's indices and to the field
applied to the binders, with `r` inductive hypotheses before it, below the parameters, `T`
motives, `q` minor premises and `m` fields. -/
def ihSpec (ls : List VLevel) (T q m r k : Nat) (ra : VRecArg) : VExpr :=
  let b := ra.binders.length
  .foralls (ra.binders.zipIdx.map fun (A, i) => (A.instL ls).reseat (T + q) k m r i) <|
    .app (.appN (.bvar (b + r + m + q + (T - 1 - ra.typeIdx)))
        (ra.indices.map fun e => (e.instL ls).reseat (T + q) k m r b))
      (.appN (.bvar (b + r + (m - 1 - k))) (VExpr.bvars b 0))

/-- A minor premise's inductive hypotheses, as `minorType` states them. -/
def ihsOf (ls : List VLevel) (T q m : Nat) (c : VConstructor) : List VExpr :=
  c.recFields.zipIdx.map fun ((k, ra), r) => ihSpec ls T q m r k ra

/-- What `loopU` keeps, having built the inductive hypotheses `vfvs` of the first `i` recursive
fields, whose positions `ks` lists. -/
structure UInv (cT : VContext) (pre : List Name) (Mp : TypeChecker.MLCtx) (pfvs : List FVarId)
    (params : List VExpr) (types : List InductiveType) (d₀ : VInductDecl) (ml : VLevel) (j : Nat)
    (Mf : TypeChecker.MLCtx) (fvs : List FVarId) (ftys : List VExpr)
    (fields : Array Expr) (ks : List Nat) (q : Nat) (Qs' : List VExpr)
    (motfvs minfvs : List FVarId) (P : VContext → Prop)
    (F₀ : List FVarId) (E₀ : TypeChecker.MLCtx) (c₀ : VConstructor) (i : Nat)
    (vfvs : List FVarId) (c : VConstructor) (E : TypeChecker.MLCtx)
    (ρE : Lift) (cb : VContext) : Prop where
  ctor : d₀.CtorFacts cb.venv cb.lparams.length (VLevel.shift pre.length cT.lparams.length) j c
  ftysEq : c.fields.map (·.type) = ftys
  recs : c.recFields.map (·.1) = ks.take i
  pred : P cb
  fvars : cb.mlctx.vlctx.fvars = vfvs.reverse ++ F₀
  len : vfvs.length = i
  ext : Ext E cb ρE
  tele : E.IsTele (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs)
    (params.map (·.instL (VLevel.shift pre.length cT.lparams.length)) ++
      d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml ++ Qs' ++
      VExpr.liftTele (types.length + q)
        (ftys.map (·.instL (VLevel.shift pre.length cT.lparams.length))) ++
      ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c)
  lift : ∃ hk', VLCtx.FVLift' (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx
    (E.dropN i hk').vlctx 0 ((Lift.skipN .refl (types.length + q)).consN fvs.length) 0
  recArgs : ∀ k f ra, c.fields[k]? = some f → f.recArg = some ra →
    d₀.RecArgAt cT.venv cT.lparams.length params ftys k f.type ra
  recTr : ∀ k f ra, c.fields[k]? = some f → f.recArg = some ra →
    ∃ hj : ra.typeIdx < types.length,
      TrExprS cT.venv cT.lparams (bvCtx (ftys.take k) ++ Mp.vlctx) fields[k]!
        (.foralls ra.binders (.appN (.const types[ra.typeIdx].name (VLevel.params cT.lparams.length))
          (VExpr.bvars params.length (k + ra.binders.length) ++ ra.indices))) ∧
      (∀ n us, fields[k]! = .const n us → ra.binders = [])
  base : ∃ hk, E.dropN i hk = E₀
  head : c.name = c₀.name ∧ c.type = c₀.type ∧ c.indices = c₀.indices ∧
    c.fields.map (·.level) = c₀.fields.map (·.level)

theorem loopU.WF [VEnv.Injective] {blockNames : NameSet} {cT : VContext} {pre : List Name}
    (hpre : ∀ u ∈ pre, u ∉ cT.lparams)
    {Mp : TypeChecker.MLCtx} {pfvs : List FVarId} {params : List VExpr}
    (hMpT : Mp.IsTele pfvs params) {stats : InductiveStats}
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = cT.lparams.map .param)
    {types : List InductiveType}
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    (hNM : NotMentionsOK cT.venv cT.lparams stats types)
    (hBN : ∀ t ∈ types, blockNames.contains t.name)
    (hUs : cT.lparams.Nodup) {d₀ : VInductDecl} (hd₀p : d₀.params = params)
    (hd₀T : d₀.types.length = types.length)
    (hd₀t : ∀ t (ht : t < types.length), ∃ T', d₀.types[t]? = some T' ∧
      T'.name = types[t].name ∧ stats.nindices[t]? = some T'.indices.length)
    {ml : VLevel} {j : Nat}
    {Mf : TypeChecker.MLCtx} {hMf : Mf.WF cT.venv cT.lparams} {fvs : List FVarId}
    {ftys : List VExpr} (hMfT : Mf.IsTele (pfvs ++ fvs) (params ++ ftys))
    (hMfBase : ∃ hk, Mf.dropN fvs.length hk = Mp)
    {fields : Array Expr}
    (hFlds : ∀ k V, ftys[k]? = some V → ∃ N,
      TrExprS cT.venv cT.lparams (bvCtx (ftys.take k) ++ Mp.vlctx) fields[k]! N ∧
      cT.venv.IsDefEqU cT.lparams.length ((ftys.take k).reverse ++ params.reverse) V N)
    {ks : List Nat} {u : List (Expr × Expr)}
    (hksp : ks.Pairwise (· < ·))
    (hurel : List.Forall₂ (RecFieldEntry cT stats fields ftys fvs Mf) ks u)
    {q : Nat} {Qs' : List VExpr} (hq : Qs'.length = q) {motfvs minfvs : List FVarId}
    (hmot : motfvs.length = types.length) (hmin : minfvs.length = q)
    {recInfos : Array RecInfo}
    (hrec : ∀ t (ht : t < types.length), recInfos[t]!.motive = .fvar (motfvs[t]'(hmot ▸ ht)))
    {F₀ : List FVarId} {E₀ : TypeChecker.MLCtx} {c₀ : VConstructor} {P : VContext → Prop}
    (hP : ∀ cb name ty ty' bi h1 h2, P cb → P (cb.push name ty ty' bi h1 h2))
    (hPV : ∀ cb, P cb → cT.venv ≤ cb.venv ∧ cb.lparams = pre ++ cT.lparams ∧
      d₀.BlockFacts cb.venv cb.lparams.length (VLevel.shift pre.length cT.lparams.length))
    {k : Array Expr → M α} {Q}
    (H : ∀ vfvs c E ρE cb,
      UInv cT pre Mp pfvs params types d₀ ml j Mf fvs ftys fields ks q Qs' motfvs minfvs P F₀
        E₀ c₀ ks.length vfvs c E ρE cb →
      WF cb (k (vfvs.map .fvar).toArray) Q) :
    ∀ n i vfvs c E ρE cb, ks.length = i + n →
      UInv cT pre Mp pfvs params types d₀ ml j Mf fvs ftys fields ks q Qs' motfvs minfvs P F₀
        E₀ c₀ i vfvs c E ρE cb →
      WF cb (mkRecInfos.loopU stats blockNames u.toArray recInfos i (vfvs.map .fvar).toArray k) Q := by
  have hul : u.length = ks.length := (Lean4Lean.List.Forall₂.length_eq hurel).symm
  have hlenp : pfvs.length = params.length := hMpT.length_eq
  have hfl : ftys.length = fvs.length := by
    have := hMfT.length_eq; simp [hlenp] at this; omega
  have hndMf : (pfvs ++ fvs).Nodup := by
    have := hMf.tr.wf.fvars_nodup; rw [hMfT.fvars] at this; exact List.nodup_reverse.1 this
  have hdisjF : ∀ x ∈ fvs, x ∉ pfvs := fun x hx hxp =>
    (List.nodup_append.1 hndMf).2.2 x hxp x hx rfl
  have hdnames : d₀.names = types.map (·.name) := by
    refine List.ext_getElem (by simp [VInductDecl.names, hd₀T]) fun t h1 h2 => ?_
    obtain ⟨T'', hT'', hn, -⟩ := hd₀t t (by simpa using h2)
    simp only [VInductDecl.names, List.getElem_map]
    rw [Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hT''), hn]
  intro n
  induction n with
  | zero =>
    intro i vfvs c E ρE cb hn hI
    rw [mkRecInfos.loopU, dif_neg (by simp [hul]; omega)]
    obtain rfl : i = ks.length := by omega
    exact H _ _ _ _ _ hI
  | succ n ih =>
    intro i vfvs c E ρE cb hn hI
    rw [mkRecInfos.loopU, dif_pos (by simp [hul]; omega)]
    have hi : i < ks.length := by omega
    have hiu : i < u.length := by omega
    have hrel_i : RecFieldEntry cT stats fields ftys fvs Mf ks[i] u[i] := by
      obtain ⟨b, hb, hrel⟩ := List.Forall₂.getElem?_l hurel (List.getElem?_eq_getElem hi)
      rw [List.getElem?_eq_getElem hiu] at hb; cases hb; exact hrel
    obtain ⟨hk, hfv_eq, hndom_eq, hrec_some⟩ := hrel_i
    have hui_eq : u.toArray[i]'(by simp [hul]; omega) = u[i] := rfl
    rw [hui_eq]
    generalize hu_pair : u[i] = pair at hfv_eq hndom_eq hrec_some ⊢
    obtain ⟨ui, uiTy⟩ := pair
    dsimp only at hfv_eq hndom_eq hrec_some ⊢
    subst hfv_eq
    obtain ⟨itIdx, hitRec⟩ := Option.isSome_iff_exists.1 hrec_some
    -- Lift checkIHBinders
    refine WF.bind (WF.liftExcept (Q := fun _ => mkRecInfos.checkIHBinders blockNames uiTy = .ok ())
      (by intro _ h; exact h)) fun _ hchk => ?_
    -- Small context `Mk = Mf.dropN (fvs.length - ks[i]) _`
    have hk2 : fvs.length - ks[i] ≤ Mf.length := by
      have := hMfT.length; simp at this; omega
    let Mk := Mf.dropN (fvs.length - ks[i]) hk2
    have hMkWF : Mk.WF cT.venv cT.lparams := hMf.dropN _ hk2
    have hMkT : Mk.IsTele (pfvs ++ fvs.take ks[i]) (params ++ ftys.take ks[i]) := by
      obtain ⟨_, hT'⟩ := hMfT.dropN' (fvs.length - ks[i]) (by simp [hfl]; omega)
      have hlen' : (params ++ ftys).length - (fvs.length - ks[i]) = pfvs.length + ks[i] := by
        simp [hfl, hlenp]; omega
      have htk1 : (pfvs ++ fvs).take (pfvs.length + ks[i]) = pfvs ++ fvs.take ks[i] := by
        rw [List.take_append, List.take_of_length_le (by omega)]
        simp
      have htk2 : (params ++ ftys).take (pfvs.length + ks[i]) = params ++ ftys.take ks[i] := by
        rw [List.take_append, List.take_of_length_le (by omega)]
        have : pfvs.length + ks[i] - params.length = ks[i] := by omega
        rw [this]
      rw [hlen', htk1, htk2] at hT'
      exact hT'
    obtain ⟨hkb, hbase⟩ := hMfBase
    have hMkLen : ks[i] ≤ Mk.length := by rw [hMkT.length]; simp; omega
    have hMkDrop : Mk.dropN ks[i] hMkLen = Mp := by
      rw [TypeChecker.MLCtx.dropN_dropN Mf _ _ hk2 hMkLen (by omega)]
      rw [TypeChecker.MLCtx.dropN_congr (show fvs.length - ks[i] + ks[i] = fvs.length by omega) _ hkb]
      exact hbase
    -- `uiTy` translates to `N_k` in `Mk.vlctx`
    obtain ⟨N_k, hNk_bv, hNk_def⟩ := hFlds ks[i] (ftys[ks[i]]'(hfl ▸ hk))
      (List.getElem?_eq_getElem (hfl ▸ hk))
    have hNk_tr : TrExprS cT.venv cT.lparams Mk.vlctx uiTy N_k := by
      rw [hndom_eq]
      exact TrExprS.instantiateTop cT.envAt.tr.wf.ordered ks[i] hMkT hMkWF
        (by simp; omega) (by simp [hfl]; omega) hMkLen (by rw [hMkDrop]; exact hNk_bv)
    -- `ParamsAt Mk.vlctx ks[i] pfvs`
    obtain ⟨Δtop, hsplit, hΔl, hΔv, hbotT⟩ := hMkT.vlctx_split ks[i] (by simp; omega)
      (by simp [hfl]) hMkLen
    have hPA : ParamsAt Mk.vlctx ks[i] pfvs := by
      have hfv := hMkWF.tr.wf.fvwf
      rw [hsplit] at hfv ⊢
      have := ParamsAt.tele_vlam hbotT hfv (fun x hx => (hΔv x hx).2)
      rwa [hΔl] at this
    -- Extract `ra` from `recArgIdx?_tr`
    obtain ⟨As, is, hitT, hisl, hNk_eq, hisM, hAsM, hconst_empty⟩ :=
      recArgIdx?_tr hUs hpar hlev hind hNM hBN hPA (fun x hx => (hMkT.vlam_entries x hx).2)
        (ys := []) hMkWF.tr.wf hNk_tr hitRec
    simp only [List.length_nil, Nat.add_zero] at hNk_eq
    have hAsM' : As.all (!·.mentions (types.map (·.name))) = true := hAsM hchk
    let ra : VRecArg := ⟨As, itIdx, is⟩
    -- Build `d₀.CtorFacts` for `c.setRecArg ks[i] ra`
    obtain ⟨hCle, hlps, hBF⟩ := hPV cb hI.pred
    have henvB := hBF.wf
    have hcl : c.fields.length = fvs.length := by rw [← hfl, ← hI.ftysEq, List.length_map]
    obtain ⟨f, hfk⟩ : ∃ f, c.fields[ks[i]]? = some f :=
      ⟨_, List.getElem?_eq_getElem (l := c.fields) (hcl ▸ hk)⟩
    have hfty : f.type = ftys[ks[i]]'(hfl ▸ hk) := by
      have := congrArg (·[ks[i]]?) hI.ftysEq
      simp only [List.getElem?_map, hfk, Option.map_some,
        List.getElem?_eq_getElem (hfl ▸ hk)] at this
      exact Option.some.inj this
    obtain ⟨T', hT', hT'n, hT'i⟩ := hd₀t itIdx hitT
    have hisl' : is.length = T'.indices.length := by
      rw [hisl, getElem!_pos stats.nindices itIdx (Array.getElem?_eq_some_iff.1 hT'i).1,
        (Array.getElem?_eq_some_iff.1 hT'i).2]
    have hshl : (VLevel.shift pre.length cT.lparams.length).length = cT.lparams.length := by
      simp [VLevel.shift]
    have hls : ∀ l ∈ VLevel.shift pre.length cT.lparams.length, l.WF cb.lparams.length := by
      rw [hlps]; simpa using VLevel.shift_wf
    have htake : (c.fields.take ks[i]).map (·.type.instL (VLevel.shift pre.length cT.lparams.length)) =
        (ftys.take ks[i]).map (·.instL (VLevel.shift pre.length cT.lparams.length)) := by
      rw [← hI.ftysEq]; simp [List.map_take, Function.comp_def]
    have hra : ∃ T, d₀.types[ra.typeIdx]? = some T ∧ ra.indices.length = T.indices.length ∧
        cb.venv.IsDefEqU cb.lparams.length (((c.fields.take ks[i]).map
            (·.type.instL (VLevel.shift pre.length cT.lparams.length))).reverse ++
            (d₀.params.map (·.instL (VLevel.shift pre.length cT.lparams.length))).reverse)
          (f.type.instL (VLevel.shift pre.length cT.lparams.length))
          (.foralls (ra.binders.map (·.instL (VLevel.shift pre.length cT.lparams.length)))
            (.appN (.const T.name (VLevel.shift pre.length cT.lparams.length))
            (VExpr.bvars d₀.params.length (ks[i] + ra.binders.length) ++
              ra.indices.map (·.instL (VLevel.shift pre.length cT.lparams.length))))) := by
      refine ⟨T', hT', hisl', ?_⟩
      rw [htake, hd₀p, hfty]
      have h1 := (hNk_def.instL hls).mono hCle
      rw [hNk_eq] at h1
      simp only [VExpr.instL_foralls, VExpr.instL_appN, List.map_append, VExpr.instL_bvars,
        VExpr.instL, VLevel.params_inst hshl, List.map_reverse] at h1
      rw [hT'n, ← hlenp]
      exact h1
    have hC' := hI.ctor.setRecArg hfk hra
    -- `ihSpec` is a type in `E`
    have hrl : c.recFields.length = i := by
      have := congrArg List.length hI.recs; simp at this; omega
    have hihl : (ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length
        c).length = i := by simp [ihsOf, hrl]
    obtain ⟨Tj, hTj, -, -⟩ := hI.ctor.ctor
    have hF := hBF.only hC'
    have hcj := VInductDecl.mem_only_ctors_self (c := c.setRecArg ks[i] ra) hTj
    have hk'' : (c.setRecArg ks[i] ra).fields[ks[i]]? = some { f with recArg := some ra } := by
      rw [VConstructor.setRecArg_getElem?, if_pos rfl, hfk]; rfl
    have hty := VInductDecl.minor_ih (v := ml) hF (VInductDecl.mem_allCtors_of_ctors hcj) hk'' rfl
      Qs' (ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c) hq hihl
    simp only [VInductDecl.only_allTypes_length, VInductDecl.allTypes_of_aux hBF.aux,
      VInductDecl.only_types_length, VInductDecl.only_motiveTypes, VInductDecl.only_params,
      VConstructor.map_type_instL_setRecArg, VConstructor.setRecArg_length, hd₀T, hd₀p] at hty
    have hEctx : E.vlctx.toCtx =
        (ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c).reverse ++
        (VExpr.liftTele (types.length + q)
          (ftys.map (·.instL (VLevel.shift pre.length cT.lparams.length)))).reverse ++
        Qs'.reverse ++ (d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml).reverse ++
        (params.map (·.instL (VLevel.shift pre.length cT.lparams.length))).reverse := by
      rw [hI.tele.toCtx]; simp
    have hcfm : c.fields.map (·.type.instL (VLevel.shift pre.length cT.lparams.length)) =
        ftys.map (·.instL (VLevel.shift pre.length cT.lparams.length)) := by
      rw [← hI.ftysEq]; simp [Function.comp_def]
    rw [hcfm, hcl, ← hEctx] at hty
    -- Lift `Mk` into `E` via `reseatLift`
    obtain ⟨hk', W2⟩ := hI.lift
    have W3 := hI.tele.fvlift_top i (fvs₂ := vfvs)
      (tys₂ := ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c)
      hI.len (by rw [hI.len, hihl]) hk'
    have hMfT' := hMfT.instL (VLevel.shift pre.length cT.lparams.length)
    rw [show pfvs ++ fvs = (pfvs ++ fvs.take ks[i]) ++ fvs.drop ks[i] by simp,
      show params ++ ftys = (params ++ ftys.take ks[i]) ++ ftys.drop ks[i] by simp,
      List.map_append] at hMfT'
    have W1 := hMfT'.fvlift_top (fvs.length - ks[i]) (by simp) (by simp [hfl])
      (by rw [TypeChecker.MLCtx.length_instL]; exact hk2)
    rw [TypeChecker.MLCtx.dropN_instL _ _ _ hk2] at W1
    have W₀ : VLCtx.FVLift' (Mk.instL (VLevel.shift pre.length cT.lparams.length)).vlctx E.vlctx 0
        (reseatLift (types.length + q) ks[i] fvs.length i) 0 := W1.comp (W2.comp W3)
    -- Locate `motfvs[itIdx]` and `fvs[ks[i]]` in `E`
    have hndE : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs).Nodup := by
      have := hI.ext.wf.fvars_nodup; rw [hI.tele.fvars] at this; exact List.nodup_reverse.1 this
    have hm := hI.tele.find?_fvar hndE (j := pfvs.length + itIdx) (by simp; omega)
    have hu_find := hI.tele.find?_fvar hndE (j := pfvs.length + types.length + q + ks[i])
      (by simp [hmot, hmin]; omega)
    have hmget : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs)[pfvs.length + itIdx]'(by simp; omega) =
        motfvs[itIdx]'(hmot ▸ hitT) := by
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
      simp
    have hfget : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs)[pfvs.length + types.length + q + ks[i]]'(by
        simp [hmot, hmin]; omega) = fvs[ks[i]] := by
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_append_right (by simp only [List.length_append, hmot]; omega)]
      rw [List.getElem_append_right (by simp only [List.length_append, hmot, hmin]; omega)]
      rw [List.getElem_append_left (by omega)]
      congr 1; omega
    have hmi : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs).length - 1 - (pfvs.length + itIdx) =
        i + fvs.length + q + (types.length - 1 - itIdx) := by
      simp [hmot, hmin, hI.len]; omega
    have hui_pos : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs).length - 1 -
        (pfvs.length + types.length + q + ks[i]) = i + (fvs.length - 1 - ks[i]) := by
      simp [hmot, hmin, hI.len]; omega
    rw [hmget, hmi] at hm
    rw [hfget, hui_pos] at hu_find
    -- Translate `viTy := mapIHConclusion ...` using `mapIHConclusion_tr_forallE`
    have hspec : ihSpec (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length i ks[i] ra =
        .foralls (As.zipIdx.map fun (B, idx) =>
            (B.instL (VLevel.shift pre.length cT.lparams.length)).lift'
              ((reseatLift (types.length + q) ks[i] fvs.length i).consN idx))
          (.app (.appN (.bvar (As.length + (i + fvs.length + q + (types.length - 1 - itIdx))))
            (is.map fun e => (e.instL (VLevel.shift pre.length cT.lparams.length)).lift'
              ((reseatLift (types.length + q) ks[i] fvs.length i).consN As.length)))
          (.appN (.bvar (As.length + (i + (fvs.length - 1 - ks[i])))) (VExpr.bvars As.length 0))) := by
      simp only [ihSpec, lift'_reseatLift, ra]
      have e1 : As.length + i + fvs.length + q + (types.length - 1 - itIdx) =
          As.length + (i + fvs.length + q + (types.length - 1 - itIdx)) := by omega
      have e2 : As.length + i + (fvs.length - 1 - ks[i]) =
          As.length + (i + (fvs.length - 1 - ks[i])) := by omega
      rw [e1, e2]
    have hty_E : cb.venv.IsType cb.lparams.length E.vlctx.toCtx
        (ihSpec (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length i ks[i] ra) :=
      hty
    have htr_vi : TrExprS cb.venv cb.lparams E.vlctx
        (mkRecInfos.mapIHConclusion stats (.fvar fvs[ks[i]]) Expr.forallE
          (mkAppN recInfos[·]!.motive) uiTy 0)
        (ihSpec (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length i ks[i] ra) := by
      rw [hspec] at hty_E ⊢
      have hHeadTr : TrExprS cb.venv cb.lparams
          (bvCtx (As.zipIdx.map fun (B, idx) =>
            (B.instL (VLevel.shift pre.length cT.lparams.length)).lift'
              ((reseatLift (types.length + q) ks[i] fvs.length i).consN idx)) ++ E.vlctx)
          recInfos[itIdx]!.motive
          (.bvar (As.length + (i + fvs.length + q + (types.length - 1 - itIdx)))) := by
        rw [hrec itIdx hitT]
        obtain ⟨A', hA'⟩ := find?_bvCtx_fvar (As.zipIdx.map fun (B, idx) =>
            (B.instL (VLevel.shift pre.length cT.lparams.length)).lift'
              ((reseatLift (types.length + q) ks[i] fvs.length i).consN idx)) hm
        simp only [List.length_map, List.length_zipIdx] at hA'
        have e3 : i + fvs.length + q + (types.length - 1 - itIdx) + As.length =
            As.length + (i + fvs.length + q + (types.length - 1 - itIdx)) := by omega
        rw [e3] at hA'
        exact .fvar hA'
      have := mapIHConclusion_tr_forallE henvB hpre hlps hCle hpar hlev hind hUs hPA W₀ hu_find
        hitT (mkHead := (mkAppN recInfos[·]!.motive)) (headE := recInfos[itIdx]!.motive)
        (fun _ => rfl) uiTy [] As
        (by simpa [hNk_eq] using hNk_tr) hitRec
        (by simpa using hI.ext.wf.tr.wf)
        (by simpa using hHeadTr)
        (by simpa using hty_E)
      simpa using this
    -- Bind `getLCtx` and `withLocalDecl`
    refine WF.bind (Q := fun _ => True) (fun _ _ => trivial) fun _ _ => ?_
    refine WF.withLocalDecl (hI.ext.trExprS htr_vi) (hI.ext.isType hty) ?_
    -- Update invariant
    have hbefore : ∀ x ∈ ks.take i, x < ks[i] := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hr
      simp only [List.getElem_take]
      exact List.pairwise_iff_getElem.1 hksp r i (by omega) hi (by omega)
    have hlt : ∀ p ∈ c.recFields, p.1 < ks[i] := fun p hp =>
      hbefore _ (hI.recs ▸ List.mem_map_of_mem hp)
    have hnone : (c.fields[ks[i]]'(hcl ▸ hk)).recArg = none := by
      cases h : (c.fields[ks[i]]'(hcl ▸ hk)).recArg with
      | none => rfl
      | some ra₀ =>
        exfalso
        have hm' : ((ks[i], ra₀) : Nat × VRecArg) ∈ c.recFields := by
          simp only [VConstructor.recFields, List.mem_filterMap]
          exact ⟨(c.fields[ks[i]]'(hcl ▸ hk), ks[i]), List.mem_zipIdx_iff_getElem?.2 (by simp),
            by simp [h]⟩
        exact Nat.lt_irrefl _ (hlt _ hm')
    have hrecs' : (c.setRecArg ks[i] ra).recFields = c.recFields ++ [(ks[i], ra)] :=
      VConstructor.recFields_setRecArg (hcl ▸ hk) hnone hlt ra
    have hihs : ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length
        (c.setRecArg ks[i] ra) =
        ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c ++
          [ihSpec (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length i ks[i] ra] := by
      simp [ihsOf, hrecs', List.zipIdx_append, hrl]
    have harr : (vfvs.map Expr.fvar).toArray.push (.fvar ⟨cb.ngen.curr⟩) =
        ((vfvs ++ [FVarId.mk cb.ngen.curr]).map Expr.fvar).toArray := by simp
    rw [harr]
    have hRA : d₀.RecArgAt cT.venv cT.lparams.length params ftys ks[i] f.type ra := by
      refine ⟨T', hT', hisl', ?_, ?_, ?_⟩
      · rw [hfty, hT'n, ← hlenp, ← hNk_eq]; exact hNk_def
      · rw [hdnames]; exact hAsM'
      · rw [hdnames]; exact hisM
    have hconst_ra : ∀ n us, fields[ks[i]]! = .const n us → ra.binders = [] := by
      intro n us hfc
      have huiC : uiTy = .const n us := by
        rw [hndom_eq, hfc, Expr.instantiateRev_eq_instantiate',
          Expr.instantiate'_eq_instantiateList (by
            intro a ha
            simp only [List.toList_toArray, List.mem_reverse] at ha
            have ha' : a ∈ List.map Expr.fvar (List.take ks[i] fvs) := ha
            obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha'
            rfl)]
        exact Expr.instantiateList_eq_self rfl
      exact hconst_empty n us huiC
    have hlift : VLCtx.FVLift' (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx
        (E.dropN i hk').vlctx 0 ((Lift.skipN .refl (types.length + q)).consN fvs.length) 0 := W2
    refine ih (i + 1) (vfvs ++ [FVarId.mk cb.ngen.curr]) (c.setRecArg ks[i] ra) _ _ _ (by omega)
      { ctor := hC'
        ftysEq := by rw [VConstructor.setRecArg_types]; exact hI.ftysEq
        recs := by
          rw [hrecs', List.map_append, hI.recs, List.take_add_one, List.getElem?_eq_getElem hi]; rfl
        pred := hP _ _ _ _ _ _ _ hI.pred
        fvars := by show VLCtx.fvars (_ :: cb.mlctx.vlctx) = _; simp [VLCtx.fvars_cons_some, hI.fvars]
        len := by simp [hI.len]
        ext := hI.ext.push htr_vi hty
        tele := by rw [hihs]; simpa using hI.tele.vlam
        lift := ⟨by simp [TypeChecker.MLCtx.length]; omega, by
          rw [TypeChecker.MLCtx.dropN_congr (show i + 1 = i + 1 from rfl) _
            (by simp [TypeChecker.MLCtx.length]; omega)]
          exact hlift⟩
        recArgs := fun k' f' ra' hk' hra' => by
          rw [VConstructor.setRecArg_getElem?] at hk'
          split at hk'
          · subst k'; rw [hfk] at hk'; cases hk'; cases hra'; exact hRA
          · exact hI.recArgs k' f' ra' hk' hra'
        recTr := fun k' f' ra' hk' hra' => by
          rw [VConstructor.setRecArg_getElem?] at hk'
          split at hk'
          · subst k'; rw [hfk] at hk'; cases hk'; cases hra'
            refine ⟨hitT, ?_, hconst_ra⟩
            rw [← hlenp, ← hNk_eq]; exact hNk_bv
          · exact hI.recTr k' f' ra' hk' hra'
        base := by
          obtain ⟨hkb', hb'⟩ := hI.base
          exact ⟨by simp [TypeChecker.MLCtx.length]; omega, hb'⟩
        head := by
          obtain ⟨h1, h2, h3, h4⟩ := hI.head
          refine ⟨h1, h2, h3, ?_⟩
          rw [← h4]
          apply List.ext_getElem? fun m => ?_
          simp only [VConstructor.setRecArg, List.getElem?_map, List.getElem?_modify]
          split <;> cases c.fields[m]? <;> rfl }

/-! ## Minor premise body, type, and `ctorMinor.WF` -/

/-- A minor premise's type, `Π fields ihs, body` in the kernel's local context, translates over a
view `E` of it holding the fields and inductive hypotheses on top. -/
theorem minorTy_tr {env : VEnv} {Us : List Name} (henv : env.WF) {lctx : LocalContext}
    {E : TypeChecker.MLCtx} (hE : E.WF env Us) {Bfvs fvs vfvs : List FVarId}
    {Btys Ftys Itys : List VExpr} (hT : E.IsTele (Bfvs ++ fvs ++ vfvs) (Btys ++ Ftys ++ Itys))
    (hfl : fvs.length = Ftys.length) (hvl : vfvs.length = Itys.length)
    (hag : ∀ x ∈ fvs ++ vfvs, (lctx.find? x).map LocalDecl.erase =
      (E.lctx.find? x).map LocalDecl.erase)
    {e : Expr} {e' : VExpr} (he : TrExprS env Us E.vlctx e e')
    (heT : env.IsType Us.length E.vlctx.toCtx e') :
    ∃ hk : fvs.length + vfvs.length ≤ E.length,
      TrExprS env Us (E.dropN (fvs.length + vfvs.length) hk).vlctx
        (lctx.mkForall (fvs.map .fvar).toArray (lctx.mkForall (vfvs.map .fvar).toArray e))
        (.foralls (Ftys ++ Itys) e') ∧
      env.IsType Us.length (E.dropN (fvs.length + vfvs.length) hk).vlctx.toCtx
        (.foralls (Ftys ++ Itys) e') ∧
      ∃ E₁ hk₁ hk₂, E.dropN vfvs.length hk₁ = E₁ ∧
        lctx.mkForall (fvs.map .fvar).toArray (lctx.mkForall (vfvs.map .fvar).toArray e) =
          E₁.mkForall fvs.length hk₂ (E.mkForall vfvs.length hk₁ e) := by
  obtain ⟨hk₁, eq₁, trS₁, isT₁⟩ := mkForall_tele (lctx := lctx) henv hE
    (fvs₁ := Bfvs ++ fvs) (fvs₂ := vfvs) (tys₁ := Btys ++ Ftys) (tys₂ := Itys) hT hvl
    (fun x hx => hag x (List.mem_append_right _ hx)) he heT
  obtain ⟨-, -, -, -, hT₁⟩ := hT.vlctx_split vfvs.length rfl hvl hk₁
  have hE₁ := hE.dropN vfvs.length hk₁
  have hag₁ : ∀ x ∈ fvs, (lctx.find? x).map LocalDecl.erase =
      ((E.dropN vfvs.length hk₁).lctx.find? x).map LocalDecl.erase := by
    intro x hx
    rw [hag x (List.mem_append_left _ hx)]
    have hx' : x ∈ (E.dropN vfvs.length hk₁).vlctx.fvars := by
      rw [hT₁.fvars]; simp [hx]
    rw [hE.find?_dropN vfvs.length hk₁ hx']
  obtain ⟨hk₂, eq₂, trS₂, isT₂⟩ := mkForall_tele (lctx := lctx) henv hE₁
    (fvs₁ := Bfvs) (fvs₂ := fvs) (tys₁ := Btys) (tys₂ := Ftys) hT₁ hfl hag₁
    trS₁ isT₁
  have hk : fvs.length + vfvs.length ≤ E.length := by
    have := TypeChecker.MLCtx.length_dropN E vfvs.length hk₁; omega
  have e₂ : (E.dropN vfvs.length hk₁).dropN fvs.length hk₂ =
      E.dropN (fvs.length + vfvs.length) hk := by
    rw [TypeChecker.MLCtx.dropN_dropN E _ _ hk₁ hk₂ (by omega)]
    exact TypeChecker.MLCtx.dropN_congr (Nat.add_comm _ _) _ _
  refine ⟨hk, ?_, ?_, _, hk₁, hk₂, rfl, by rw [eq₁, eq₂]⟩
  · rw [eq₁, eq₂, ← e₂, VExpr.foralls_append]; exact trS₂
  · rw [← e₂, VExpr.foralls_append]; exact isT₂

/-- A minor premise's body, the motive at the constructor's indices applied to the constructor at
the parameters and fields, translates over a view `E` of the kernel's context, once the
translation is typed. -/
theorem minorBody_tr {env : VEnv} {Us : List Name} (henv : env.WF) {E : TypeChecker.MLCtx}
    (hE : E.WF env Us) {pfvs Ofvs fvs vfvs : List FVarId} {Ptys Otys Ftys Itys : List VExpr}
    (hT : E.IsTele (pfvs ++ Ofvs ++ fvs ++ vfvs) (Ptys ++ Otys ++ Ftys ++ Itys))
    {mfv : FVarId} {mpos : Nat} {mty : VExpr}
    (hm : E.vlctx.find? (.inr mfv) = some (.bvar mpos, mty))
    {itIndices : List Expr} {idx' : List VExpr}
    (hidx : List.Forall₂ (TrExprS env Us E.vlctx) itIndices idx')
    {cn : Name} {ls : List Level} {ls' : List VLevel}
    (hc : TrExprS env Us E.vlctx (.const cn ls) (.const cn ls')) {v : VLevel}
    (hty : env.HasType Us.length E.vlctx.toCtx
      (.app (.appN (.bvar mpos) idx') (.appN (.const cn ls')
        (VExpr.bvars pfvs.length (Ofvs.length + fvs.length + vfvs.length) ++
          VExpr.bvars fvs.length vfvs.length))) (.sort v)) :
    TrExprS env Us E.vlctx
      (.app (mkAppN (.fvar mfv) itIndices.toArray)
        (mkAppN (mkAppN (.const cn ls) (pfvs.map .fvar).toArray) (fvs.map .fvar).toArray))
      (.app (.appN (.bvar mpos) idx') (.appN (.const cn ls')
        (VExpr.bvars pfvs.length (Ofvs.length + fvs.length + vfvs.length) ++
          VExpr.bvars fvs.length vfvs.length))) := by
  have hΓ := hE.tr.wf.toCtx
  obtain ⟨A, B, hF, hA⟩ := VExpr.WF.app_inv henv.ordered hΓ ⟨_, hty⟩
  have trF := TrExprS.mkAppN_of_wf henv.ordered hΓ (.fvar hm) hidx ⟨_, hF⟩
  have hnd : (pfvs ++ Ofvs ++ fvs ++ vfvs).Nodup := by
    have := hE.fvars_nodup; rw [hT.fvars] at this; exact List.nodup_reverse.1 this
  have hall := hT.fvars_tr (env := env) (Us := Us) hnd
  have hb : VExpr.bvars (pfvs ++ Ofvs ++ fvs ++ vfvs).length 0 =
      VExpr.bvars pfvs.length (Ofvs.length + fvs.length + vfvs.length) ++
        VExpr.bvars Ofvs.length (fvs.length + vfvs.length) ++
        VExpr.bvars fvs.length vfvs.length ++ VExpr.bvars vfvs.length 0 := by
    have e1 := VExpr.bvars_append pfvs.length (Ofvs.length + (fvs.length + vfvs.length)) 0
    have e2 := VExpr.bvars_append Ofvs.length (fvs.length + vfvs.length) 0
    have e3 := VExpr.bvars_append fvs.length vfvs.length 0
    simp only [Nat.add_zero] at e1 e2 e3
    simp only [List.append_assoc]
    rw [e3, e2, show Ofvs.length + fvs.length + vfvs.length =
      Ofvs.length + (fvs.length + vfvs.length) by omega, e1]
    simp
  rw [hb, List.map_append, List.map_append, List.map_append] at hall
  have h1 := List.Forall₂.take_append (by simp [VExpr.bvars]) hall
  have h2 := List.Forall₂.take_append (by simp [VExpr.bvars]) h1
  have hP := List.Forall₂.take_append (by simp [VExpr.bvars]) h2
  have hFv := List.Forall₂.drop_append (by simp [VExpr.bvars]) h1
  rw [mkAppN_append, show (pfvs.map Expr.fvar).toArray ++ (fvs.map Expr.fvar).toArray =
    ((pfvs ++ fvs).map Expr.fvar).toArray by simp]
  have trI := TrExprS.mkAppN_of_wf henv.ordered hΓ hc
    ((Lean4Lean.List.Forall₂.append_of_left (by simp [VExpr.bvars])).2 ⟨hP, hFv⟩) ⟨_, hA⟩
  rw [List.map_append]; exact .app hF hA trF trI

/-- The facts about the block `loopInd2` works from: the parameters `Mp`, the kernel's view of the
block, its specification head `d₀` (without constructors), the motives `loopInd1` opened, and
the `CtorData` table recorded by `checkConstructors`. -/
structure MinorsSetup (cT : VContext) (pre : List Name) (Mp : TypeChecker.MLCtx) (pfvs : List FVarId)
    (params : List VExpr) (stats : InductiveStats) (types : List InductiveType)
    (d₀ : VInductDecl) (motfvs : List FVarId) (heads : List (Array Expr × Expr))
    (recInfos : Array RecInfo) : Prop where
  MpT : Mp.IsTele pfvs params
  par : stats.params.toList = pfvs.map .fvar
  lev : stats.levels = cT.lparams.map .param
  ind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels
  lpnd : cT.lparams.Nodup
  prend : (pre ++ cT.lparams).Nodup
  names : (types.map (·.name)).Nodup
  d₀params : d₀.params = params
  d₀len : d₀.types.length = types.length
  d₀types : ∀ t (ht : t < types.length), ∃ T', d₀.types[t]? = some T' ∧
    T'.name = types[t].name ∧ stats.nindices[t]? = some T'.indices.length
  motlen : motfvs.length = types.length
  motives : ∀ t (ht : t < types.length),
    recInfos[t]!.motive = .fvar (motfvs[t]'(motlen ▸ ht))
  heads : ∀ t, t < types.length → (recInfos[t]!.indices, recInfos[t]!.major) = heads[t]!
  ctorData : CtorDataAll cT Mp pfvs params types stats
  nonPrim : ∀ t (ht : t < types.length), ∀ ct ∈ types[t].ctors,
    spineIn (BFree (· ∈ d₀.types.map (·.name))) ct.type →
    params.length < declareConstructors.arity 0 ct.type →
    ∀ T ∈ d₀.types, Environment.primitives.contains T.name = false
  notDummy : ∀ T ∈ d₀.types, T.name ≠ `_inhabitedExprDummy
  envB : ∀ t (ht : t < types.length), ∀ ct ∈ types[t].ctors,
    spineIn (BFree (· ∈ d₀.types.map (·.name))) ct.type →
    params.length < declareConstructors.arity 0 ct.type →
    ∀ n ci, cT.env.find? n = some ci → n ∉ d₀.types.map (·.name) →
      ci.SuppIn fun m => m ∉ d₀.types.map (·.name)
  MpB : ∀ fv d, Mp.lctx.find? fv = some d →
    d.type.SuppIn (BFree (· ∈ d₀.types.map (·.name))) ∧
    d.value'.SuppIn (BFree (· ∈ d₀.types.map (·.name)))

theorem MinorsSetup.indB {cT : VContext} {pre : List Name} {Mp : TypeChecker.MLCtx}
    {pfvs : List FVarId} {params : List VExpr} {stats : InductiveStats}
    {types : List InductiveType} {d₀ : VInductDecl} {motfvs : List FVarId}
    {heads : List (Array Expr × Expr)} {recInfos : Array RecInfo}
    (hS : MinorsSetup cT pre Mp pfvs params stats types d₀ motfvs heads recInfos) :
    ∀ j, j < stats.indConsts.size →
      ∃ n us, stats.indConsts[j]! = .const n us ∧ n ∈ d₀.types.map (·.name) := by
  intro j hj
  have hjt : j < types.length := by
    rw [← Array.length_toList, hS.ind] at hj; simpa using hj
  obtain ⟨T', h1, h2, -⟩ := hS.d₀types j hjt
  refine ⟨types[j].name, stats.levels, ?_, List.mem_map.2 ⟨T', List.mem_of_getElem? h1, h2⟩⟩
  rw [getElem!_pos _ j hj, ← Array.getElem_toList]; simp [hS.ind]

/-- Each entry of a telescope context is a type over the ones before it. -/
theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.entry_isType {env : VEnv} {Us : List Name}
    {m : TypeChecker.MLCtx} {fvs : List FVarId} {tys : List VExpr} (h : m.IsTele fvs tys)
    (hm : m.WF env Us) : ∀ k (hk : k < tys.length),
      env.IsType Us.length (tys.take k).reverse tys[k] := by
  induction h with
  | nil => intro k hk; simp at hk
  | @vlam m fvs tys fv name ty ty' bi h ih =>
    obtain ⟨h1, -, -, h4⟩ := hm
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k tys.length with hk' | hk'
    · rw [List.getElem_append_left hk', List.take_append_of_le_length (Nat.le_of_lt hk')]
      exact ih h1 k hk'
    · obtain rfl : k = tys.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
      simpa [h.toCtx] using h4

/-- Entries that agree one by one, each in the context of the second telescope's entries before
it. -/
theorem teleDefEq_of_getElem {env : VEnv} {U : Nat} : ∀ {Γ : List VExpr} {Ds Fs : List VExpr},
    Ds.length = Fs.length →
    (∀ k D F, Ds[k]? = some D → Fs[k]? = some F →
      env.IsDefEqU U ((Fs.take k).reverse ++ Γ) D F) →
    env.TeleDefEq U Γ Ds Fs
  | _, [], [], _, _ => .nil
  | Γ, D :: Ds, F :: Fs, hl, h =>
    .cons (by simpa using h 0 D F rfl rfl)
      (teleDefEq_of_getElem (Γ := F :: Γ) (by simpa using hl) fun k D' F' h1 h2 => by
        simpa using h (k + 1) D' F' h1 h2)

/-- What `loopCtors` establishes about a constructor `ct` of the `j`th type, declared at
`C' = Π ps Ds, I params idx`, with recorded data `cd`: the specification's constructor `c`,
its fields read at the types `cd` recorded, and its recursive-field correspondence with `cd.fields`. -/
structure CtorOut (cT : VContext) (pre : List Name) (Mp : TypeChecker.MLCtx)
    (params : List VExpr) (types : List InductiveType) (stats : InductiveStats)
    (d₀ : VInductDecl) (VB : VEnv) (UB : Nat) (j : Nat) (ct : Constructor) (cd : CtorData)
    (C' : VExpr) (ps Ds idx : List VExpr) (c : VConstructor) : Prop where
  name : c.name = ct.name
  type : c.type = C'
  indices : c.indices = idx
  len : c.fields.length = Ds.length
  defeq : ∀ k D f, Ds[k]? = some D → c.fields[k]? = some f →
    cT.venv.IsDefEqU cT.lparams.length
      (((c.fields.take k).map (·.type)).reverse ++ params.reverse) D f.type
  within : ∀ (k : Nat) (D : VExpr) (f : VField), Ds[k]? = some D → c.fields[k]? = some f →
    D.StripsToBy (fun n => (∃ v, cT.env.find? n = some (.defnInfo v)) ∧ cT.venv.AnnotDef n)
      f.type
  sort : ∀ k f, c.fields[k]? = some f →
    cT.venv.HasType cT.lparams.length
      (((c.fields.take k).map (·.type)).reverse ++ params.reverse) f.type (.sort f.level) ∧
    f.level.WF cT.lparams.length
  recArg : ∀ k f ra, c.fields[k]? = some f → f.recArg = some ra →
    d₀.RecArgAt cT.venv cT.lparams.length params ((c.fields).map (·.type)) k f.type ra
  facts : d₀.CtorFacts VB UB (VLevel.shift pre.length cT.lparams.length) j c
  recFree : spineIn (BFree (· ∈ d₀.types.map (·.name))) ct.type → ∀ f ∈ c.fields, f.recArg = none
  first : params.length = 0 → ∀ nm D b bi, ct.type = .forallE nm D b bi →
    D.consumeTypeAnnotations' = D → ∀ f, c.fields[0]? = some f →
      TrExprS cT.venv cT.lparams [] D f.type ∧
      ∀ n us ax ra, D = .const n us → cT.env.find? n = some (.axiomInfo ax) →
        f.recArg = some ra → ra.binders = []
  views : ∀ (k : Nat) (D : VExpr) (f : VField), Ds[k]? = some D → c.fields[k]? = some f →
    f.type = D.stripN ((ct.type.domStrips.drop params.length)[k]?.getD 0)
  /-- `cd` matches `c`'s field types and recursive fields, so `mkRecRules` gets the exact same
  reading when it walks `cd` again. -/
  cdArity : declareConstructors.arity 0 cd.type = c.fields.length
  cdTr : TrExprS cT.venv cT.lparams Mp.vlctx cd.type
    (.foralls (c.fields.map (·.type))
      (.appN (.const (types[j]!).name (VLevel.params cT.lparams.length))
        (VExpr.bvars params.length c.fields.length ++ idx)))
  cdRec : ∀ k (hk : k < c.fields.length),
    match c.fields[k].recArg with
    | none => recArgIdx? stats cd.fields[k]! = none
    | some ra =>
      recArgIdx? stats cd.fields[k]! = some ra.typeIdx ∧
      ∃ hj : ra.typeIdx < types.length,
        TrExprS cT.venv cT.lparams (bvCtx ((c.fields.take k).map (·.type)) ++ Mp.vlctx) cd.fields[k]!
          (.foralls ra.binders (.appN (.const types[ra.typeIdx].name (VLevel.params cT.lparams.length))
            (VExpr.bvars params.length (k + ra.binders.length) ++ ra.indices)))

theorem ctorMinor.WF [VEnv.Injective] {blockNames : NameSet} {cT : VContext} {X : Name → Prop}
    {pre : List Name} {Mp : TypeChecker.MLCtx} {hMp : Mp.WF cT.venv cT.lparams} {pfvs : List FVarId}
    {params : List VExpr} {stats : InductiveStats} {types : List InductiveType}
    (hNM : NotMentionsOK cT.venv cT.lparams stats types)
    (hBN : ∀ t ∈ types, blockNames.contains t.name)
    {d₀ : VInductDecl} {motfvs : List FVarId} {heads : List (Array Expr × Expr)} {recInfos : Array RecInfo}
    (hS : MinorsSetup cT pre Mp pfvs params stats types d₀ motfvs heads recInfos) {ml : VLevel}
    {j : Nat} (hj : j < types.length) {ct : Constructor} {cd : CtorData}
    (hct : ct ∈ types[j].ctors)
    (hcdOK : CtorDataOK cT Mp pfvs params stats j types[j] ct cd)
    {C' : VExpr} {ps Ds idx : List VExpr}
    (hctr : TrExprS cT.venv cT.lparams [] ct.type C')
    (hC'T : cT.venv.IsType cT.lparams.length [] C')
    (hshape : C' = .foralls (ps ++ Ds) (.appN (.const types[j].name
      (VLevel.params cT.lparams.length)) (VExpr.bvars params.length Ds.length ++ idx)))
    (harity : declareConstructors.arity 0 ct.type = ps.length + Ds.length)
    (htele : cT.venv.TeleDefEq cT.lparams.length [] ps params)
    {q : Nat} {Qs' : List VExpr} (hq : Qs'.length = q) {minfvs : List FVarId}
    (hmin : minfvs.length = q) {Mmin : TypeChecker.MLCtx}
    (hMminT : Mmin.IsTele (pfvs ++ motfvs ++ minfvs)
      (params.map (·.instL (VLevel.shift pre.length cT.lparams.length)) ++
        d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml ++ Qs'))
    (hWmin : VLCtx.FVLift' (Mp.instL (VLevel.shift pre.length cT.lparams.length)).vlctx
      Mmin.vlctx 0 (Lift.skipN .refl (types.length + q)) 0)
    {P : VContext → Prop}
    (hP : ∀ cb name ty ty' bi h1 h2, P cb → P (cb.push name ty ty' bi h1 h2))
    (hPB : ∀ cb, P cb → cT.venv ≤ cb.venv ∧ cb.lparams = pre ++ cT.lparams ∧
      d₀.BlockFacts cb.venv cb.lparams.length (VLevel.shift pre.length cT.lparams.length))
    (hPC : ∀ cb, P cb → cb.venv.constants ct.name = some ⟨cT.lparams.length, C'⟩)
    {indTypeName : Name} {K : Expr → M α} {Q} {cb : VContext}
    (H : ∀ (minorFv : FVarId) (c : VConstructor) (cb' : VContext) ρp' ρmin' name ty,
      CtorOut cT pre Mp params types stats d₀ cb'.venv cb'.lparams.length j ct cd C' ps Ds idx c →
      Sub X pre ρp' (cT.small Mp hMp) cb' →
      Ext (.vlam minorFv name ty
        (d₀.minorType (VLevel.shift pre.length cT.lparams.length) q j c) .default Mmin) cb'
        ρmin' →
      P cb' → (∃ cbX : VContext, P cbX ∧ minorFv = ⟨cbX.ngen.curr⟩) →
      WF cb' (K (.fvar minorFv)) Q)
    {ρp ρmin : Lift} (hsub : Sub X pre ρp (cT.small Mp hMp) cb)
    (hEmin : Ext Mmin cb ρmin) (hPcb : P cb) :
    WF cb (mkRecInfos.loopCtorArgs stats cd.fields cd.type fun t bu u => do
      let (itIdx, itIndices) := getIIndices stats t
      let introApp := mkAppN (mkAppN (.const ct.name stats.levels) stats.params) bu
      let motiveApp := Expr.app (mkAppN recInfos[itIdx]!.motive itIndices) introApp
      mkRecInfos.loopU stats blockNames u recInfos 0 #[] fun v => do
      let lctx ← getLCtx
      let minorTy := lctx.mkForall bu <| lctx.mkForall v motiveApp
      let minorName := ct.name.replacePrefix indTypeName .anonymous
      withLocalDecl minorName .default (← consumeTypeAnnotations minorTy) fun minor =>
        K minor) Q := by
  have hMpT := hS.MpT
  have hlenp : pfvs.length = params.length := hMpT.length_eq
  have hpsl : ps.length = params.length := htele.length_eq
  have hpre : ∀ u ∈ pre, u ∉ cT.lparams := fun u hu hl =>
    (List.nodup_append.1 hS.prend).2.2 u hu u hl rfl
  -- Unpack `CtorDataOK` against `hctr`
  obtain ⟨ps₁, Ds₁, Vs, ix₁, hC'eq₁, -, hpsl₁, -, hcdAr, -, hVsl₁, hcdTr, hVsDef, hcdFsz, hcdFlds⟩ :=
    hcdOK.spec C' hctr
  have hcdFree := hcdOK.free
  have hcdFirst := hcdOK.first
  -- Show `ps₁ ++ Ds₁ = ps ++ Ds` and `ix₁ = idx`
  have hAppInj : ps₁ ++ Ds₁ = ps ++ Ds ∧
      VExpr.appN (.const types[j].name (VLevel.params cT.lparams.length))
        (VExpr.bvars params.length Ds₁.length ++ ix₁) =
      VExpr.appN (.const types[j].name (VLevel.params cT.lparams.length))
        (VExpr.bvars params.length Ds.length ++ idx) := by
    have h1 := hC'eq₁.symm.trans hshape
    have hnf : ∀ (args : List VExpr) A B,
        VExpr.appN (.const types[j].name (VLevel.params cT.lparams.length)) args ≠ .forallE A B := by
      intro args A B hfe
      have := congrArg VExpr.appHead hfe
      simp [VExpr.appHead, VExpr.appHead_appN] at this
    exact VExpr.foralls_inj' (hnf _) (hnf _) h1
  have hpsEq : ps₁ = ps := by
    have := congrArg (List.take params.length) hAppInj.1
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at this
    exact this
  have hDsEq : Ds₁ = Ds := by
    have := congrArg (List.drop params.length) hAppInj.1
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)] at this
    simpa using this
  have hixEq : ix₁ = idx := by
    have hR := hAppInj.2
    rw [hDsEq] at hR
    exact List.append_cancel_left (VExpr.appN_const_inj hR)
  subst ps₁ Ds₁ ix₁
  -- Walk `cd.type` with `loopCtorArgs.WF`
  refine loopCtorArgs.WF hpre hMpT (hMp := hMp) (cd := cd) (Vs := Vs)
    (R := .appN (.const types[j].name (VLevel.params cT.lparams.length))
      (VExpr.bvars params.length Ds.length ++ idx))
    (by rw [hcdAr, hVsl₁]) hcdTr hEmin hWmin hMminT
    (P := fun cb' => P cb' ∧ (∃ ρ, Ext Mmin cb' ρ) ∧ (∃ ρ, Sub X pre ρ (cT.small Mp hMp) cb'))
    (fun cb' _ _ _ _ h1 h2 ⟨hP1, ⟨ρ', hE'⟩, ⟨ρs, hsub'⟩⟩ =>
      ⟨hP _ _ _ _ _ _ _ hP1, ⟨_, hE'.skip h1 h2⟩, ⟨_, hsub'.skip h1 h2⟩⟩)
    (fun cb' ⟨hP1, _⟩ => let ⟨h1, h2, h3⟩ := hPB cb' hP1; ⟨h1, h2, h3.wf⟩)
    ⟨hPcb, ⟨_, hEmin⟩, ⟨_, hsub⟩⟩ ?cont
  case cont =>
  intro t fvs ks u Mf hMf cb₁ hI hfV htfb
  obtain ⟨hP1, ⟨ρm1, hEm1⟩, ⟨ρs1, hsub1⟩⟩ := hI.pred
  have hfl : Vs.length = fvs.length := hfV.symm
  have htakeV : Vs.take fvs.length = Vs := List.take_of_length_le (by omega)
  have hMfT : Mf.IsTele (pfvs ++ fvs) (params ++ Vs) := by rw [← htakeV]; exact hI.tele
  have hndMf : (pfvs ++ fvs).Nodup := by
    have := hMf.tr.wf.fvars_nodup; rw [hMfT.fvars] at this; exact List.nodup_reverse.1 this
  have hdisjF : ∀ x ∈ fvs, x ∉ pfvs := fun x hx hxp =>
    (List.nodup_append.1 hndMf).2.2 x hxp x hx rfl
  -- Constructor result `t.instantiateRev (fvs.map .fvar).toArray`
  obtain ⟨hkbase, hbase⟩ := hI.base
  have htrR : TrExprS cT.venv cT.lparams Mf.vlctx (t.instantiateRev (fvs.map .fvar).toArray)
      (.appN (.const types[j].name (VLevel.params cT.lparams.length))
        (VExpr.bvars params.length Ds.length ++ idx)) := by
    have htr0 := hI.tr
    rw [htakeV, hfV, List.drop_length, VExpr.foralls] at htr0
    exact TrExprS.instantiateTop cT.envAt.tr.wf.ordered fvs.length hMfT hMf rfl hfl hkbase
      (by rw [hbase]; exact htr0)
  -- `isValidIndApp?` on the instantiated constructor result = `some j`
  obtain ⟨bvs', hbvsDisj, hbvsVal⟩ := hcdOK.resValid
  have hval_res : isValidIndApp? stats (t.instantiateRev (fvs.map .fvar).toArray) = some j := by
    have h1 := isValidIndApp?_of_idx hS.ind hS.names hj hbvsVal
    rw [isValidIndApp?_instantiateRev hS.par hS.ind hbvsDisj] at h1
    rw [isValidIndApp?_instantiateRev hS.par hS.ind hdisjF, htfb]
    exact h1
  obtain ⟨hidx1, hidx2⟩ := getIIndices_eq hval_res
  obtain ⟨_, hvalI⟩ := isValidIndApp?_some hval_res
  have hPA : ParamsAt Mf.vlctx fvs.length pfvs := by
    obtain ⟨Δtop, hsplit, hΔl, hΔv, hbotT⟩ := hMfT.vlctx_split fvs.length rfl hfl.symm
      (by rw [hMfT.length]; simp)
    have hfv := hMf.tr.wf.fvwf
    rw [hsplit] at hfv ⊢
    have := ParamsAt.tele_vlam hbotT hfv (fun x hx => (hΔv x hx).2)
    rwa [hΔl] at this
  obtain ⟨is, hisl, hV₀, hisTr, -⟩ :=
    validIndApp_tr_shape hS.lpnd hS.par hS.lev hS.ind hPA hvalI hj htrR
  have hisidx : is = idx := by
    have hRE := hV₀
    rw [hlenp, hfV, hVsl₁] at hRE
    exact (List.append_cancel_left (VExpr.appN_const_inj hRE)).symm
  subst hisidx
  -- The fields' sorts
  have henvT : cT.venv.WF := cT.envAt.tr.wf
  have hlv : ∀ k (hk : k < Vs.length), ∃ u, cT.venv.HasType cT.lparams.length
      ((Vs.take k).reverse ++ params.reverse) (Vs[k]'hk) (.sort u) := by
    intro k hk
    have := hMfT.entry_isType hMf (params.length + k) (by simp; omega)
    rw [List.take_append, List.take_of_length_le (by omega),
      show params.length + k - params.length = k by omega, List.reverse_append,
      List.getElem_append_right (by omega)] at this
    have h2 : cT.venv.IsType cT.lparams.length ((Vs.take k).reverse ++ params.reverse)
        (Vs[k]'hk) := by simpa using this
    exact h2
  let lv : Nat → VLevel := fun k =>
    if hk : k < Vs.length then Classical.choose (hlv k hk) else .zero
  have hlvS : ∀ k (hk : k < Vs.length), cT.venv.HasType cT.lparams.length
      ((Vs.take k).reverse ++ params.reverse) (Vs[k]'hk) (.sort (lv k)) := by
    intro k hk; simp only [lv, dif_pos hk]; exact Classical.choose_spec (hlv k hk)
  let c₀ : VConstructor :=
    ⟨ct.name, C', Vs.zipIdx.map fun (A, k) => ⟨A, lv k, none⟩, is⟩
  have hc₀t : c₀.fields.map (·.type) = Vs := by
    simp only [c₀, List.map_map]
    apply List.ext_getElem (by simp) fun i h1 h2 => by simp
  -- The constructor's type over `Vs`
  obtain ⟨hCle1, hlps1, hBF1⟩ := hPB cb₁ hP1
  have hls : ∀ l ∈ VLevel.shift pre.length cT.lparams.length, l.WF cb₁.lparams.length := by
    rw [hlps1]; simpa using VLevel.shift_wf
  have hshl : (VLevel.shift pre.length cT.lparams.length).length = cT.lparams.length := by
    simp [VLevel.shift]
  have hPFT : cT.venv.IsTele cT.lparams.length [] (params ++ Vs) := hMfT.isTele hMf
  obtain ⟨hPT, hFT⟩ := VEnv.IsTele.append_inv hPFT
  have hTD : cT.venv.TeleDefEq cT.lparams.length [] (ps ++ Ds) (params ++ Vs) :=
    VEnv.TeleDefEq.append htele (teleDefEq_of_getElem hVsl₁.symm fun k D F hD hF => by
      simpa using (hVsDef k D F hD hF).1)
  obtain ⟨-, hRps⟩ := VEnv.IsType.foralls_inv henvT.ordered (hshape ▸ hC'T)
  simp only [List.append_nil] at hRps
  have hctxD := VEnv.TeleDefEq.defeqCtx henvT (Γ' := []) hTD .zero trivial hPFT
  simp only [List.append_nil] at hctxD
  have hRpar := hRps.defeqDFC henvT.ordered hctxD
  have hC'eq : cT.venv.IsDefEqU cT.lparams.length [] C'
      (.foralls (params ++ Vs) (.appN (.const types[j].name
        (VLevel.params cT.lparams.length)) (VExpr.bvars params.length Ds.length ++ is))) := by
    rw [hshape]; exact VEnv.TeleDefEq.foralls henvT trivial hTD hPFT (by simpa using hRpar)
  have hcT := VEnv.HasType.const (Γ := []) (hPC cb₁ hP1) hls (by simp [hshl])
  have hC'eq' := (hC'eq.instL hls).mono hCle1
  simp only [List.map_nil, VExpr.instL_foralls, VExpr.instL_appN, VExpr.instL, List.map_append,
    VExpr.instL_bvars, VLevel.params_inst hshl] at hC'eq'
  have hcT' := hcT.defeqU_r hBF1.wf trivial hC'eq'
  obtain ⟨T', hT', hT'n, hT'i⟩ := hS.d₀types j hj
  have hc₀l : c₀.fields.length = Ds.length := by simp [c₀, hVsl₁]
  have hisl' : is.length = T'.indices.length := by
    rw [hisl, getElem!_pos stats.nindices j (Array.getElem?_eq_some_iff.1 hT'i).1,
      (Array.getElem?_eq_some_iff.1 hT'i).2]
  have hcf₀ : d₀.CtorFacts cb₁.venv cb₁.lparams.length (VLevel.shift pre.length cT.lparams.length)
      j c₀ := by
    have hmapt : c₀.fields.map (·.type.instL (VLevel.shift pre.length cT.lparams.length)) =
        Vs.map (·.instL (VLevel.shift pre.length cT.lparams.length)) := by
      rw [← hc₀t]; simp [Function.comp_def]
    refine ⟨?_, ⟨T', hT', hisl', ?_⟩, ?_⟩
    · rw [hmapt, hS.d₀params]
      have := (hFT.instL hls).mono hCle1
      simpa [List.map_reverse] using this
    · rw [hmapt, hS.d₀params, hc₀l, hT'n]
      exact hcT'
    · intro k f ra hk hra
      simp only [c₀, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at hk
      obtain ⟨_, -, rfl⟩ := hk
      cases hra
  -- Run `loopU.WF`
  obtain ⟨N, ρN, hEN, hWN, hNT, hNk, hNb⟩ := hI.comp
  have hrec₀ : c₀.recFields = [] := by
    have hnone : ∀ f ∈ c₀.fields, f.recArg = none := by
      simp only [c₀, List.mem_map]; rintro f ⟨⟨x, k⟩, _, rfl⟩; rfl
    simp only [VConstructor.recFields, List.filterMap_eq_nil_iff]
    rintro ⟨f, k⟩ hm
    have := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hm)
    simp [hnone f this]
  have hNT' : N.IsTele (pfvs ++ motfvs ++ minfvs ++ fvs ++ [])
      (params.map (·.instL (VLevel.shift pre.length cT.lparams.length)) ++
        d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml ++ Qs' ++
        VExpr.liftTele (types.length + q)
          (Vs.map (·.instL (VLevel.shift pre.length cT.lparams.length))) ++
        ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c₀) := by
    rw [ihsOf, hrec₀, VExpr.liftTele_eq_liftTele', VExpr.liftTele'_eq_zipIdx]
    rw [htakeV] at hNT
    simpa [List.zipIdx_map, Function.comp_def] using hNT
  have hrec_eq : (getIIndices stats (t.instantiateRev (fvs.map .fvar).toArray)).1 = j := hidx1
  dsimp only
  rw [hrec_eq]
  refine loopU.WF hpre hMpT hS.par hS.lev hS.ind hNM hBN hS.lpnd hS.d₀params hS.d₀len hS.d₀types
    (ml := ml) (j := j) (hMf := hMf) hMfT hI.base hcdFlds hI.ks_pw hI.u_rel hq hS.motlen hmin hS.motives
    (F₀ := cb₁.mlctx.vlctx.fvars) (E₀ := N) (c₀ := c₀)
    (P := fun cb' => P cb' ∧ (∃ ρ, Ext Mmin cb' ρ) ∧ (∃ ρ, Sub X pre ρ (cT.small Mp hMp) cb'))
    (fun cb' _ _ _ _ h1 h2 ⟨hP', ⟨ρ', hE'⟩, ⟨ρs, hsub'⟩⟩ =>
      ⟨hP _ _ _ _ _ _ _ hP', ⟨_, hE'.skip h1 h2⟩, ⟨_, hsub'.skip h1 h2⟩⟩)
    (fun cb' ⟨h, _⟩ => hPB cb' h) ?minor ks.length 0 [] c₀ N ρN cb₁ (by simp)
    { ctor := hcf₀
      ftysEq := hc₀t
      recs := by simp [hrec₀]
      pred := ⟨hP1, ⟨_, hEm1⟩, ⟨_, hsub1⟩⟩
      fvars := by simp
      len := rfl
      ext := hEN
      tele := by simpa using hNT'
      lift := ⟨Nat.zero_le _, hWN⟩
      recArgs := fun k f ra hk hra => by
        simp only [c₀, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at hk
        obtain ⟨_, -, rfl⟩ := hk; cases hra
      recTr := fun k f ra hk hra => by
        simp only [c₀, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at hk
        obtain ⟨_, -, rfl⟩ := hk; cases hra
      base := ⟨Nat.zero_le _, rfl⟩
      head := ⟨rfl, rfl, rfl, rfl⟩ }
  case minor =>
  intro vfvs c E ρE cb₂ hU
  obtain ⟨hP2, ⟨ρm2, hEm2⟩, ⟨ρs2, hsub2⟩⟩ := hU.pred
  obtain ⟨hcn, hcty, hcidx, hclv⟩ := hU.head
  refine WF.bind (Q := (· = cb₂.lctx)) (fun _ h => by cases h; rfl) fun lctx hl => ?_
  subst hl
  rw [hS.motives j hj]
  obtain ⟨hCle2, hlps2, hBF2⟩ := hPB cb₂ hP2
  have henv2 := hBF2.wf
  have hET := hU.tele
  have hEwf := hU.ext.wf
  have hu : (ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length
      c).length = vfvs.length := by
    have h1 := congrArg List.length hU.recs
    simp only [List.length_map, List.length_take] at h1
    simp [ihsOf, h1, hU.len]
  have hcl : c.fields.length = fvs.length := by rw [← hfl, ← hU.ftysEq, List.length_map]
  have hrl : c.recFields.length = vfvs.length := by simpa [ihsOf] using hu
  have hcfm : c.fields.map (·.type.instL (VLevel.shift pre.length cT.lparams.length)) =
      Vs.map (·.instL (VLevel.shift pre.length cT.lparams.length)) := by
    rw [← hU.ftysEq]; simp [Function.comp_def]
  have hconc := VInductDecl.minor_concl (v := ml) (hBF2.only hU.ctor)
    (VInductDecl.mem_allCtors_of_ctors (VInductDecl.mem_only_ctors_self hT'))
    (VInductDecl.allTypes_getElem?_of_types (by rw [VInductDecl.only_types_getElem?, hT']; rfl)) Qs'
    (ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c) hq
    (by simp [ihsOf])
  obtain ⟨T'', hT''⟩ : ∃ T'', (d₀.only j c).types[j]? = some T'' :=
    ⟨_, by rw [VInductDecl.only_types_getElem?, hT']; rfl⟩
  rw [VInductDecl.ctorAppAt_of_none (VInductDecl.allTypes_getElem?_of_types hT'')
    (VInductDecl.only_nested hBF2.nested _ _ _ (List.mem_of_getElem? hT''))] at hconc
  simp only [VInductDecl.only_allTypes_length, VInductDecl.allTypes_of_aux hBF2.aux,
    VInductDecl.only_types_length, VInductDecl.only_motiveTypes,
    VInductDecl.only_params, hS.d₀len, hS.d₀params, hcl, hrl, hcfm] at hconc
  have hEctx : E.vlctx.toCtx =
      (ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c).reverse ++
      (VExpr.liftTele (types.length + q)
        (Vs.map (·.instL (VLevel.shift pre.length cT.lparams.length)))).reverse ++
      Qs'.reverse ++ (d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml).reverse ++
      (params.map (·.instL (VLevel.shift pre.length cT.lparams.length))).reverse := by
    rw [hET.toCtx]; simp
  rw [← hEctx] at hconc
  -- Motive, indices, constructor in `E`
  have hndE : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs).Nodup := by
    have := hEwf.fvars_nodup; rw [hET.fvars] at this; exact List.nodup_reverse.1 this
  have hm := hET.find?_fvar hndE (j := pfvs.length + j) (by simp [hS.motlen]; omega)
  have hmget : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs)[pfvs.length + j]'(by simp [hS.motlen]; omega) =
      motfvs[j]'(hS.motlen ▸ hj) := by
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hS.motlen]; omega)]
    simp
  have hmi : (pfvs ++ motfvs ++ minfvs ++ fvs ++ vfvs).length - 1 - (pfvs.length + j) =
      vfvs.length + fvs.length + q + (types.length - 1 - j) := by
    simp [hS.motlen, hmin]; omega
  rw [hmget, hmi] at hm
  obtain ⟨hk', W2⟩ := hU.lift
  have hk'' : vfvs.length ≤ E.length := hU.len ▸ hk'
  rw [TypeChecker.MLCtx.dropN_congr hU.len.symm hk' hk''] at W2
  have W3 := hET.fvlift_top vfvs.length (fvs₂ := vfvs)
    (tys₂ := ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c) rfl
    (by omega) hk''
  have W1 : VLCtx.FVLift' (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx
      (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx 0
      (Lift.skipN .refl (fvs.length - fvs.length)) 0 := by rw [Nat.sub_self]; exact .refl
  have W : VLCtx.FVLift' (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx E.vlctx 0
      (reseatLift (types.length + q) fvs.length fvs.length vfvs.length) 0 :=
    W1.comp (W2.comp W3)
  have hpsz : stats.params.size = pfvs.length := by
    rw [← Array.length_toList, hS.par, List.length_map]
  have hidxE : List.Forall₂ (TrExprS cb₂.venv cb₂.lparams E.vlctx)
      (getIIndices stats (t.instantiateRev (fvs.map .fvar).toArray)).2.toList
      (c.indices.map fun e => (e.instL (VLevel.shift pre.length cT.lparams.length)).reseat
        (types.length + q) fvs.length fvs.length vfvs.length 0) := by
    rw [hidx2, hpsz, hcidx, List.forall₂_map_right_iff]
    refine Lean4Lean.List.Forall₂.imp (fun _ _ h => ?_) hisTr
    have h1 := (h.lparams_append hpre).mono hCle2
    rw [← TypeChecker.MLCtx.vlctx_instL, ← hlps2] at h1
    have h2 := h1.weakFV' henv2.ordered W hEwf.tr.wf
    simp only [Lift.consN, lift'_reseatLift0] at h2
    exact h2
  have hlvl : stats.levels.mapM (VLevel.ofLevel cb₂.lparams) =
      some (VLevel.shift pre.length cT.lparams.length) := by
    rw [hlps2, hS.lev]; exact mapM_ofLevel_params pre hS.prend
  have hcn' : c.name = ct.name := hcn
  have hconst : TrExprS cb₂.venv cb₂.lparams E.vlctx (.const c.name stats.levels)
      (.const c.name (VLevel.shift pre.length cT.lparams.length)) := by
    rw [hcn']; exact .const (hPC cb₂ hP2) hlvl (by simp [hS.lev])
  have hETa : E.IsTele (pfvs ++ (motfvs ++ minfvs) ++ fvs ++ vfvs)
      (params.map (·.instL (VLevel.shift pre.length cT.lparams.length)) ++
        (d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml ++ Qs') ++
        VExpr.liftTele (types.length + q)
          (Vs.map (·.instL (VLevel.shift pre.length cT.lparams.length))) ++
        ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c) := by
    simpa only [List.append_assoc] using hET
  have hbv : params.length = pfvs.length := hlenp.symm
  have hbv2 : types.length + q + fvs.length + vfvs.length =
      (motfvs ++ minfvs).length + fvs.length + vfvs.length := by
    simp [hS.motlen, hmin]
  rw [hbv, hbv2] at hconc
  have hbody := minorBody_tr henv2 hEwf hETa hm hidxE hconst hconc
  have hag : ∀ x ∈ fvs ++ vfvs, (cb₂.lctx.find? x).map LocalDecl.erase =
      (E.lctx.find? x).map LocalDecl.erase := fun x hx =>
    hU.ext.lctx x (by
      rw [hET.fvars, List.mem_reverse]; simp only [List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr hx)
  obtain ⟨hkM, htrM, hTM, E₁, hk₁, hk₂, hE₁, heqM⟩ := minorTy_tr henv2 hEwf
    (Bfvs := pfvs ++ motfvs ++ minfvs) hET (by simp [hfl]) (by simp [hu]) hag hbody ⟨_, hconc⟩
  have hMmin : E.dropN (fvs.length + vfvs.length) hkM = Mmin := by
    obtain ⟨hkb, hb⟩ := hU.base
    have hkb' : vfvs.length ≤ E.length := hU.len ▸ hkb
    rw [TypeChecker.MLCtx.dropN_congr hU.len.symm hkb hkb'] at hb
    have hNk' : fvs.length ≤ (E.dropN vfvs.length hkb').length := by
      rw [TypeChecker.MLCtx.length_dropN]; omega
    rw [← TypeChecker.MLCtx.dropN_congr (Nat.add_comm vfvs.length fvs.length) (by omega) hkM,
      ← TypeChecker.MLCtx.dropN_dropN E _ _ hkb' hNk', TypeChecker.MLCtx.dropN_of_eq hb hNk' hNk]
    exact hNb
  rw [hMmin] at htrM hTM
  have hmt : d₀.minorType (VLevel.shift pre.length cT.lparams.length) q j c =
      .foralls (VExpr.liftTele (types.length + q)
          (Vs.map (·.instL (VLevel.shift pre.length cT.lparams.length))) ++
        ihsOf (VLevel.shift pre.length cT.lparams.length) types.length q fvs.length c)
      (.app (.appN (.bvar (vfvs.length + fvs.length + q + (types.length - 1 - j)))
        (c.indices.map fun e => (e.instL (VLevel.shift pre.length cT.lparams.length)).reseat
          (types.length + q) fvs.length fvs.length vfvs.length 0))
        (.appN (.const c.name (VLevel.shift pre.length cT.lparams.length))
          (VExpr.bvars pfvs.length ((motfvs ++ minfvs).length + fvs.length + vfvs.length) ++
            VExpr.bvars fvs.length vfvs.length))) := by
    simp only [VInductDecl.minorType, VInductDecl.allTypes_of_aux hBF2.aux,
      VInductDecl.ctorAppAt_of_none (VInductDecl.allTypes_getElem?_of_types hT')
        (hBF2.nested _ (List.mem_of_getElem? hT')),
      ihsOf, ihSpec, hS.d₀params, hS.d₀len, hcl, hrl, hcfm]
    rw [← hbv2, ← hbv]
  rw [← hmt] at htrM hTM
  have hparams : stats.params = (pfvs.map Expr.fvar).toArray := by rw [← hS.par]
  rw [show (getIIndices stats (t.instantiateRev (fvs.map .fvar).toArray)).2 =
      (getIIndices stats (t.instantiateRev (fvs.map .fvar).toArray)).2.toList.toArray by simp,
    hparams, ← hcn']
  have hstrip : ∀ X, X = cb₂.lctx.mkForall (fvs.map Expr.fvar).toArray
      (cb₂.lctx.mkForall (vfvs.map Expr.fvar).toArray
        (.app (mkAppN (.fvar (motfvs[j]'(hS.motlen ▸ hj)))
            (getIIndices stats (t.instantiateRev (fvs.map .fvar).toArray)).2.toList.toArray)
          (mkAppN (mkAppN (.const c.name stats.levels) (pfvs.map Expr.fvar).toArray)
            (fvs.map Expr.fvar).toArray))) → stripAnnotations cb₂.env X = .ok X := by
    rintro _ rfl
    rw [heqM]
    subst hE₁
    obtain ⟨-, -, -, -, hT₁⟩ := hET.vlctx_split vfvs.length rfl (by simp [hu]) hk₁
    refine stripAnnotations_mkForall _ hT₁ _ (stripAnnotations_mkForall _ hET _ ?_)
    exact stripAnnotations_fvar_head (fv := motfvs[j]'(hS.motlen ▸ hj))
      (by simp [Expr.getAppFn, Expr.getAppFn_mkAppN'])
  refine WF.bind (consumeTypeAnnotations_of_strip (hstrip _ rfl)) fun _ he => ?_
  subst he
  refine WF.withLocalDecl (hEm2.trExprS htrM) (hEm2.isType hTM) ?_
  have hfget : ∀ k f, c.fields[k]? = some f → ∃ hk : k < Vs.length,
      f.type = Vs[k] ∧ f.level = lv k := by
    intro k f hk
    have hkl : k < Vs.length := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
    refine ⟨hkl, ?_, ?_⟩
    · have := congrArg (·[k]?) hU.ftysEq
      simp only [List.getElem?_map, hk, Option.map_some, List.getElem?_eq_getElem hkl] at this
      exact Option.some.inj this
    · have := congrArg (·[k]?) hclv
      simp only [List.getElem?_map, hk, Option.map_some] at this
      simp [c₀, List.getElem?_eq_getElem hkl] at this
      exact this
  have htake : ∀ k, (c.fields.take k).map (·.type) = Vs.take k := fun k => by
    rw [List.map_take, hU.ftysEq]
  -- Equivalence between `c.fields[k].recArg.isSome` and `k ∈ ks`
  have hrec_mem_ks : ∀ k (hk : k < c.fields.length),
      (c.fields[k].recArg).isSome = true ↔ k ∈ ks := by
    intro k hk
    have hrf : c.recFields.map (·.1) = ks := by
      have := hU.recs; rwa [List.take_length] at this
    constructor
    · intro hs
      obtain ⟨ra, hra⟩ := Option.isSome_iff_exists.1 hs
      have hmem : (k, ra) ∈ c.recFields := by
        simp only [VConstructor.recFields, List.mem_filterMap]
        exact ⟨(c.fields[k], k), List.mem_zipIdx_iff_getElem?.2 (by simp), by simp [hra]⟩
      rw [← hrf]; exact List.mem_map.2 ⟨(k, ra), hmem, rfl⟩
    · intro hks_m
      rw [← hrf] at hks_m
      obtain ⟨⟨k', ra⟩, hmem, hkeq⟩ := List.mem_map.1 hks_m
      dsimp only at hkeq; subst hkeq
      simp only [VConstructor.recFields, List.mem_filterMap] at hmem
      obtain ⟨⟨f, k''⟩, hz, hopt⟩ := hmem
      have hz' := List.mem_zipIdx_iff_getElem?.1 hz
      simp only [Option.map_eq_some_iff] at hopt
      obtain ⟨ra', hra', hpair⟩ := hopt
      injection hpair with hk_eq _
      subst hk_eq
      rw [List.getElem?_eq_getElem hk] at hz'
      have hfeq : c.fields[k''] = f := Option.some.inj hz'
      simp [hfeq, hra']
  refine H _ c _ _ _ _ _
    { name := hcn'
      type := hcty
      indices := hcidx
      len := by rw [hcl, hfV, hVsl₁]
      defeq := fun k D f hD hk => by
        obtain ⟨hkl, hft, -⟩ := hfget k f hk
        rw [htake, hft]; exact (hVsDef k D _ hD (List.getElem?_eq_getElem hkl)).1
      within := fun k D f hD hk => by
        obtain ⟨hkl, hft, -⟩ := hfget k f hk
        rw [hft]; exact (hVsDef k D _ hD (List.getElem?_eq_getElem hkl)).2.1
      sort := fun k f hk => by
        obtain ⟨hkl, hft, hfl'⟩ := hfget k f hk
        rw [htake, hft, hfl']
        have h1 := hlvS k hkl
        refine ⟨h1, ?_⟩
        have hPk : cT.venv.IsTele cT.lparams.length [] (params ++ Vs.take k) :=
          (VEnv.IsTele.append_inv (by rw [List.append_assoc, List.take_append_drop]; exact hPFT :
            cT.venv.IsTele cT.lparams.length [] ((params ++ Vs.take k) ++ Vs.drop k))).1
        have hΓ : OnCtx ((Vs.take k).reverse ++ params.reverse)
            (cT.venv.IsType cT.lparams.length) := by simpa using hPk.onCtx trivial
        exact (h1.isType henvT.ordered hΓ).sort_inv henvT.ordered
      recArg := fun k f ra hk hra => by
        rw [hU.ftysEq]; exact hU.recArgs k f ra hk hra
      facts := hU.ctor
      recFree := fun hz f hf => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hf
        have hkl : k < c.fields.length := (List.getElem?_eq_some_iff.1 hk).1
        have hkf : k < fvs.length := by omega
        have hfreeF : ∀ e ∈ cd.fields, e.SuppIn (BFree (· ∈ d₀.types.map (·.name))) :=
          hcdFree (· ∈ d₀.types.map (·.name)) hz
            (fun n hn => let ⟨T, hT, e⟩ := List.mem_map.1 hn
              e ▸ hS.nonPrim j hj ct hct hz (by rw [harity, hpsl]; omega) T hT)
            (fun h => let ⟨T, hT, e⟩ := List.mem_map.1 h; hS.notDummy T hT e)
            (fun n ci h hn => hS.envB j hj ct hct hz (by rw [harity, hpsl]; omega) n ci h hn)
            hS.MpB
        have hfk_supp : cd.fields[k]!.SuppIn (BFree (· ∈ d₀.types.map (·.name))) := by
          rw [getElem!_pos cd.fields k (by omega)]
          exact hfreeF _ (Array.getElem_mem _)
        have hrec_none : recArgIdx? stats cd.fields[k]! = none :=
          recArgIdx?_noOcc hS.indB hfk_supp
        have hnk : k ∉ ks := fun hkm => by
          have h1 := (hI.ks_iff k hkf).1 hkm
          rw [recArgIdx?_instantiateRev hS.par hS.ind (fun x hx => hdisjF x (List.mem_of_mem_take hx)),
            hrec_none] at h1
          cases h1
        cases hra : f.recArg with
        | none => rfl
        | some ra =>
          exfalso
          have hfeq : c.fields[k] = f := Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hk)
          exact hnk ((hrec_mem_ks k hkl).1 (by simp [hfeq, hra]))
      first := fun hp0 nm D b bi hct_eq hD f hf => by
        obtain ⟨hkl, hft, -⟩ := hfget 0 f hf
        have h0 : 0 < Vs.length := hkl
        have hps0 : ps = [] := List.eq_nil_of_length_eq_zero (hpsl.trans hp0)
        obtain ⟨D', Ds', rfl⟩ : ∃ D' Ds', Ds = D' :: Ds' :=
          match Ds, hVsl₁ with
          | D' :: Ds', _ => ⟨D', Ds', rfl⟩
          | [], h => absurd (h ▸ h0 : 0 < ([] : List VExpr).length) (by simp)
        have htr0 := hctr
        rw [hshape, hps0, hct_eq] at htr0
        simp only [List.nil_append, VExpr.foralls] at htr0
        cases htr0 with | forallE _ _ hdomD _ => ?_
        obtain ⟨⟨b', hcd0⟩, haxF⟩ := hcdFirst hp0 nm D b bi hct_eq hD
        have hMp_nil : Mp.vlctx = [] := by
          have hlen0 : Mp.length = 0 := by rw [hMpT.length]; omega
          rcases Mp with _ | _ | _
          · rfl
          · simp [TypeChecker.MLCtx.length] at hlen0
          · simp [TypeChecker.MLCtx.length] at hlen0
        have htrCd := hcdTr
        rw [hcd0, hMp_nil] at htrCd
        have hVs0 : Vs = Vs[0] :: Vs.tail := by
          cases Vs with
          | nil => simp at h0
          | cons a l => rfl
        rw [hVs0, VExpr.foralls] at htrCd
        cases htrCd with | forallE _ _ hdomCd _ => ?_
        refine ⟨by rw [hft]; exact hdomCd, fun n us ax ra hDc hax hra => ?_⟩
        obtain ⟨-, -, hconst_ra⟩ := hU.recTr 0 f ra hf hra
        have hpos : 0 < cd.fields.size := by omega
        have hf0 : cd.fields[0]! = .const n us := by
          rw [getElem!_pos cd.fields 0 hpos]
          exact haxF n us ax hDc hax hpos
        exact hconst_ra n us hf0
      views := fun k D f hD hk => by
        obtain ⟨hkl, hft, -⟩ := hfget k f hk
        rw [hft]; exact (hVsDef k D _ hD (List.getElem?_eq_getElem hkl)).2.2
      cdArity := by rw [hcdAr, hcl, hfV, hVsl₁]
      cdTr := by
        rw [hU.ftysEq, hcl, hfV, hVsl₁]
        rw [getElem!_pos types j hj]
        exact hcdTr
      cdRec := fun k hk => by
        have hkf : k < fvs.length := by omega
        cases hra : c.fields[k].recArg with
        | none =>
          have hnk : k ∉ ks := fun hkm => by
            have := (hrec_mem_ks k hk).2 hkm; simp [hra] at this
          cases hr : recArgIdx? stats cd.fields[k]! with
          | none => rfl
          | some r =>
            exfalso
            apply hnk
            rw [hI.ks_iff k hkf, recArgIdx?_instantiateRev hS.par hS.ind
              (fun x hx => hdisjF x (List.mem_of_mem_take hx)), hr]
            rfl
        | some ra =>
          have hkm : k ∈ ks := (hrec_mem_ks k hk).1 (by simp [hra])
          have hrs := (hI.ks_iff k hkf).1 hkm
          rw [recArgIdx?_instantiateRev hS.par hS.ind
            (fun x hx => hdisjF x (List.mem_of_mem_take hx))] at hrs
          obtain ⟨itIdx, hit⟩ := Option.isSome_iff_exists.1 hrs
          obtain ⟨hitT, htrF, -⟩ := hU.recTr k c.fields[k] ra (List.getElem?_eq_getElem hk) hra
          -- Show `itIdx = ra.typeIdx` from `htrF` and `hit`!
          have hit_eq : itIdx = ra.typeIdx := by
            have hMp_pa : ParamsAt Mp.vlctx 0 pfvs := by
              have := ParamsAt.tele_vlam (Δtop := []) hMpT hMp.tr.wf.fvwf nofun
              exact this
            have hbv_wf : (bvCtx (Vs.take k) ++ Mp.vlctx).WF cT.venv cT.lparams.length := by
              have hPk : cT.venv.IsTele cT.lparams.length [] (params ++ Vs.take k) :=
                (VEnv.IsTele.append_inv (by rw [List.append_assoc, List.take_append_drop]; exact hPFT :
                  cT.venv.IsTele cT.lparams.length [] ((params ++ Vs.take k) ++ Vs.drop k))).1
              have hVk := (VEnv.IsTele.append_inv hPk).2
              -- Build WF from `bvCtx` over `Mp`
              have hbv : ∀ (l : List VExpr), cT.venv.IsTele cT.lparams.length Mp.vlctx.toCtx l →
                  (bvCtx l ++ Mp.vlctx).WF cT.venv cT.lparams.length := by
                intro l hl
                obtain ⟨L, rfl⟩ : ∃ L, l = L.reverse := ⟨l.reverse, by simp⟩
                induction L with
                | nil => simpa using hMp.tr.wf
                | cons a L ihL =>
                  rw [List.reverse_cons] at hl ⊢
                  generalize L.reverse = l' at ihL hl ⊢
                  obtain ⟨hl1, hl2⟩ := VEnv.IsTele.append_inv hl
                  rw [bvCtx_snoc, List.cons_append]
                  refine ⟨ihL hl1, nofun, ?_⟩
                  cases hl2 with | cons hT _ =>
                  rw [bvCtx_toCtx]; exact hT
              exact hbv (Vs.take k) (by simpa [hMpT.toCtx] using hVk)
            obtain ⟨As', is', hitT', -, hEq', -, -, -⟩ :=
              recArgIdx?_tr hS.lpnd hS.par hS.lev hS.ind hNM hBN hMp_pa
                (fun x hx => (hMpT.vlam_entries x hx).2) (ys := Vs.take k) hbv_wf htrF hit
            have hnf : ∀ (t' : InductiveType) (args : List VExpr) A B,
                VExpr.appN (.const t'.name (VLevel.params cT.lparams.length)) args ≠ .forallE A B := by
              intro _ _ A B h
              have := congrArg VExpr.appHead h
              simp [VExpr.appHead, VExpr.appHead_appN] at this
            have ⟨_, hbodyEq⟩ := VExpr.foralls_inj'
              (fun A B h => hnf _ _ A B h) (fun A B h => hnf _ _ A B h) hEq'
            have hhd := congrArg VExpr.appHead hbodyEq
            simp only [VExpr.appHead_appN, VExpr.appHead, VExpr.const.injEq] at hhd
            exact (List.getElem_inj (xs := types.map (·.name)) (h₀ := by simpa) (h₁ := by simpa)
              hS.names).1 (by simpa using hhd.1.symm)
          subst hit_eq
          exact ⟨hit, hitT, by rw [htake]; exact htrF⟩ }
    (hsub2.skip _ _) (hEm2.push htrM hTM) (hP _ _ _ _ _ _ _ hP2) ⟨_, hP2, rfl⟩

/-! ## `loopCtors` and `loopInd2` -/

theorem MinorsSetup.modify {cT : VContext} {pre : List Name} {Mp : TypeChecker.MLCtx}
    {pfvs : List FVarId} {params : List VExpr} {stats : InductiveStats}
    {types : List InductiveType} {d₀ : VInductDecl} {motfvs : List FVarId} {heads : List (Array Expr × Expr)}
    {recInfos : Array RecInfo} (H : MinorsSetup cT pre Mp pfvs params stats types d₀ motfvs heads recInfos)
    (hsz : recInfos.size = types.length) (d : Nat) {f : RecInfo → RecInfo}
    (hf : ∀ s, (f s).motive = s.motive ∧ (f s).indices = s.indices ∧ (f s).major = s.major) :
    MinorsSetup cT pre Mp pfvs params stats types d₀ motfvs heads (recInfos.modify d f) :=
  { H with
    motives := fun t ht => by
      have h1 : t < (recInfos.modify d f).size := by simp [hsz, ht]
      have h2 : t < recInfos.size := by simp [hsz, ht]
      rw [getElem!_pos _ t h1, Array.getElem_modify]
      split
      · rw [(hf _).1, ← getElem!_pos recInfos t h2]; exact H.motives t ht
      · rw [← getElem!_pos recInfos t h2]; exact H.motives t ht
    heads := fun t ht => by
      have h1 : t < (recInfos.modify d f).size := by simp [hsz, ht]
      have h2 : t < recInfos.size := by simp [hsz, ht]
      rw [getElem!_pos _ t h1, Array.getElem_modify]
      split
      · rw [(hf _).2.1, (hf _).2.2, ← getElem!_pos recInfos t h2]; exact H.heads t ht
      · rw [← getElem!_pos recInfos t h2]; exact H.heads t ht }

/-- A minor premise added to a type's record, as `loopCtors` adds it. -/
def RecInfo.addMinor (s : RecInfo) (x : Expr) : RecInfo :=
  { s with minors := s.minors.push x }

/-- Appending a minor premise to the `d`th record keeps all the minor premises in order, when the
records after it have none. -/
theorem minors_modify (l : List RecInfo) (d : Nat) (hd : d < l.length) (x : Expr)
    (hlater : ∀ t (ht : t < l.length), d < t → l[t].minors = #[]) :
    ((l.modify d (RecInfo.addMinor · x)).map (·.minors.toList)).flatten =
      (l.map (·.minors.toList)).flatten ++ [x] := by
  obtain ⟨A, s, B, hAB, hA⟩ : ∃ A s B, l = A ++ s :: B ∧ A.length = d :=
    ⟨l.take d, l[d], l.drop (d + 1), by simp, by simp; omega⟩
  subst hAB hA
  rw [List.modify_append_cons]
  have hB : (B.map (·.minors.toList)).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := hlater (A.length + 1 + i) (by simp; omega) (by omega)
    simp only [List.getElem_append_right (show A.length ≤ A.length + 1 + i by omega),
      show A.length + 1 + i - A.length = i + 1 by omega, List.getElem_cons_succ] at this
    simp [this]
  simp [hB, RecInfo.addMinor]

/-- A constructor `ct` of the `j`th type, as `checkConstructors` leaves it: its declared type
translates to `C' = Π ps Ds, I params idx`, a type, over parameters agreeing with the block's. -/
def CtorShape (cT : VContext) (params : List VExpr) (types : List InductiveType) (j : Nat)
    (hj : j < types.length) (ct : Constructor) (C' : VExpr) (ps Ds idx : List VExpr) : Prop :=
  TrExprS cT.venv cT.lparams [] ct.type C' ∧ cT.venv.IsType cT.lparams.length [] C' ∧
  C' = .foralls (ps ++ Ds) (.appN (.const (types[j]'hj).name (VLevel.params cT.lparams.length))
    (VExpr.bvars params.length Ds.length ++ idx)) ∧
  declareConstructors.arity 0 ct.type = ps.length + Ds.length ∧
  cT.venv.TeleDefEq cT.lparams.length [] ps params

/-- What `loopCtors` leaves of a constructor: its shape and the specification's constructor,
paired with its `CtorData` `cd`. -/
def CtorDone (cT : VContext) (pre : List Name) (Mp : TypeChecker.MLCtx) (params : List VExpr)
    (types : List InductiveType) (stats : InductiveStats) (d₀ : VInductDecl)
    (VB : VEnv) (UB : Nat) (j : Nat) (hj : j < types.length)
    (ct : Constructor) (cd : CtorData) (c : VConstructor) : Prop :=
  ∃ C' ps Ds idx, CtorShape cT params types j hj ct C' ps Ds idx ∧
    CtorOut cT pre Mp params types stats d₀ VB UB j ct cd C' ps Ds idx c

/-- What `loopInd2` keeps, having opened the minor premises `minfvs` of the constructors `cds` of
the block, in order, each with the position of its type. -/
structure CtorsInv (cT : VContext) (X : Name → Prop) (pre : List Name)
    (Mp : TypeChecker.MLCtx) (hMp : Mp.WF cT.venv cT.lparams) (pfvs : List FVarId)
    (params : List VExpr) (stats : InductiveStats) (types : List InductiveType)
    (d₀ : VInductDecl) (motfvs : List FVarId) (heads : List (Array Expr × Expr)) (ml : VLevel)
    (P : VContext → Prop) (dIdx : Nat) (recInfos : Array RecInfo)
    (cds : List (Nat × VConstructor)) (minfvs : List FVarId)
    (Mmin : TypeChecker.MLCtx) (cb : VContext) (ρp ρmin : Lift) : Prop where
  setup : MinorsSetup cT pre Mp pfvs params stats types d₀ motfvs heads recInfos
  size : recInfos.size = types.length
  minlen : minfvs.length = cds.length
  tele : Mmin.IsTele (pfvs ++ motfvs ++ minfvs)
    (params.map (·.instL (VLevel.shift pre.length cT.lparams.length)) ++
      d₀.motiveTypes (VLevel.shift pre.length cT.lparams.length) ml ++
      cds.zipIdx.map fun ((j, c), q) =>
        d₀.minorType (VLevel.shift pre.length cT.lparams.length) q j c)
  lift : VLCtx.FVLift' (Mp.instL (VLevel.shift pre.length cT.lparams.length)).vlctx
    Mmin.vlctx 0 (Lift.skipN .refl (types.length + cds.length)) 0
  sub : Sub X pre ρp (cT.small Mp hMp) cb
  ext : Ext Mmin cb ρmin
  pred : P cb
  minors : (recInfos.toList.map (·.minors.toList)).flatten = minfvs.map .fvar
  later : ∀ t (ht : t < recInfos.size), dIdx < t → recInfos[t].minors = #[]
  minfresh : ∀ fv ∈ minfvs, ∃ cbX : VContext, P cbX ∧ fv = ⟨cbX.ngen.curr⟩

theorem loopCtors.WF [VEnv.Injective] {blockNames : NameSet} {cT : VContext} {X : Name → Prop}
    {pre : List Name} {Mp : TypeChecker.MLCtx} {hMp : Mp.WF cT.venv cT.lparams} {pfvs : List FVarId}
    {params : List VExpr} {stats : InductiveStats} {types : List InductiveType}
    (hNM : NotMentionsOK cT.venv cT.lparams stats types)
    (hBN : ∀ t ∈ types, blockNames.contains t.name)
    {d₀ : VInductDecl} {motfvs : List FVarId} {heads : List (Array Expr × Expr)} {ml : VLevel}
    {P : VContext → Prop}
    (hP : ∀ cb name ty ty' bi h1 h2, P cb → P (cb.push name ty ty' bi h1 h2))
    {VB : VEnv} {UB : Nat}
    (hPV : ∀ cb, P cb → cb.venv = VB ∧ cb.lparams = pre ++ cT.lparams ∧ cb.lparams.length = UB)
    (hCle : cT.venv ≤ VB)
    (hPB : d₀.BlockFacts VB UB (VLevel.shift pre.length cT.lparams.length))
    {dIdx : Nat} (hd : dIdx < types.length) {indTypeName : Name}
    (hshape : ∀ ct ∈ types[dIdx].ctors, ∃ C' ps Ds idx,
      CtorShape cT params types dIdx hd ct C' ps Ds idx ∧
      VB.constants ct.name = some ⟨cT.lparams.length, C'⟩)
    {cds₀ : List (Nat × VConstructor)} {k : Array RecInfo → M α} {Q}
    (H : ∀ recInfos cs minfvs Mmin cb ρp ρmin,
      CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx recInfos
        (cds₀ ++ cs.map (dIdx, ·)) minfvs Mmin cb ρp ρmin →
      List.Forall₂ (fun (p : Constructor × CtorData) c =>
          CtorDone cT pre Mp params types stats d₀ VB UB dIdx hd p.1 p.2 c)
        (types[dIdx].ctors.zip stats.ctors[dIdx]!.toList) cs →
      WF cb (k recInfos) Q) :
    ∀ rest done cs recInfos minfvs Mmin cb ρp ρmin,
      types[dIdx].ctors = done ++ rest →
      List.Forall₂ (fun (p : Constructor × CtorData) c =>
          CtorDone cT pre Mp params types stats d₀ VB UB dIdx hd p.1 p.2 c)
        (done.zip (stats.ctors[dIdx]!.toList.take done.length)) cs →
      CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx recInfos
        (cds₀ ++ cs.map (dIdx, ·)) minfvs Mmin cb ρp ρmin →
      WF cb (mkRecInfos.loopCtors stats blockNames indTypeName dIdx recInfos done.length rest k) Q := by
  intro rest
  induction rest with
  | nil =>
    intro done cs recInfos minfvs Mmin cb ρp ρmin hdone hcs hI
    simp only [List.append_nil] at hdone
    rw [mkRecInfos.loopCtors]
    have hcdAll := hI.setup.ctorData
    have hd_ctors : dIdx < stats.ctors.size := by
      have := Lean4Lean.List.Forall₂.length_eq hcdAll; simp at this; omega
    have hrow : List.Forall₂ (CtorDataOK cT Mp pfvs params stats dIdx types[dIdx])
        types[dIdx].ctors stats.ctors[dIdx].toList := by
      obtain ⟨b, hb, hr⟩ := List.Forall₂.getElem?_l hcdAll
        (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hd_ctors])
      rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hd] at hb; cases hb
      simpa using hr
    have hlen_cd : stats.ctors[dIdx]!.toList.length = types[dIdx].ctors.length := by
      have := (Lean4Lean.List.Forall₂.length_eq hrow).symm
      rw [getElem!_pos stats.ctors dIdx hd_ctors]; simpa using this
    rw [← hdone, ← hlen_cd, List.take_length] at hcs
    exact H _ _ _ _ _ _ _ hI (hdone ▸ hcs)
  | cons ct rest ih =>
    intro done cs recInfos minfvs Mmin cb ρp ρmin hdone hcs hI
    rw [mkRecInfos.loopCtors]
    have hct : ct ∈ types[dIdx].ctors := by rw [hdone]; simp
    have hcdAll := hI.setup.ctorData
    have hd_ctors : dIdx < stats.ctors.size := by
      have := Lean4Lean.List.Forall₂.length_eq hcdAll; simp at this; omega
    have hrow : List.Forall₂ (CtorDataOK cT Mp pfvs params stats dIdx types[dIdx])
        types[dIdx].ctors stats.ctors[dIdx].toList := by
      obtain ⟨b, hb, hr⟩ := List.Forall₂.getElem?_l hcdAll
        (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hd_ctors])
      rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hd] at hb; cases hb
      simpa using hr
    have hlen_cd : stats.ctors[dIdx].toList.length = types[dIdx].ctors.length :=
      (Lean4Lean.List.Forall₂.length_eq hrow).symm
    have hdone_lt : done.length < types[dIdx].ctors.length := by rw [hdone]; simp
    have hct_at : types[dIdx].ctors[done.length]'hdone_lt = ct := by simp [hdone]
    have hcdOK : CtorDataOK cT Mp pfvs params stats dIdx types[dIdx] ct
        stats.ctors[dIdx]![done.length]! := by
      obtain ⟨cd', hcd', h1⟩ := List.Forall₂.getElem?_l hrow (List.getElem?_eq_getElem hdone_lt)
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by simp [← Array.length_toList]; omega)] at hcd'
      cases hcd'
      rw [hct_at] at h1
      rw [getElem!_pos stats.ctors dIdx hd_ctors, getElem!_pos stats.ctors[dIdx] done.length (by
        simp [← Array.length_toList]; omega)]
      exact h1
    obtain ⟨C', ps, Ds, idx, ⟨hctr, hC'T, hsh, har, htele⟩, hcon⟩ := hshape ct hct
    refine ctorMinor.WF hNM hBN hI.setup hd hct hcdOK hctr hC'T hsh har htele (by simp) hI.minlen
      hI.tele hI.lift hP
      (fun cb' h => let ⟨h1, h2, h3⟩ := hPV cb' h; ⟨h1 ▸ hCle, h2, h1 ▸ h3 ▸ hPB⟩)
      (fun cb' h => (hPV cb' h).1 ▸ hcon) ?step hI.sub hI.ext hI.pred
    case step =>
    intro minorFv c cb' ρp' ρmin' name ty hout hsub' hext' hP' hfr'
    obtain ⟨hV', _, hU'⟩ := hPV cb' hP'
    have hsz := hI.size
    have hzip_step : (done ++ [ct]).zip (stats.ctors[dIdx]!.toList.take (done ++ [ct]).length) =
        done.zip (stats.ctors[dIdx]!.toList.take done.length) ++
          [(ct, stats.ctors[dIdx]![done.length]!)] := by
      have hlt' : done.length < stats.ctors[dIdx]!.toList.length := by
        rw [getElem!_pos stats.ctors dIdx hd_ctors]; omega
      simp only [List.length_append, List.length_singleton]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
        List.zip_append (by simp only [List.length_take]; omega)]
      simp [getElem!_pos stats.ctors[dIdx]! done.length (by rw [← Array.length_toList]; exact hlt')]
    rw [show done.length + 1 = (done ++ [ct]).length by simp]
    refine ih (done ++ [ct]) (cs ++ [c])
      (recInfos.modify dIdx (RecInfo.addMinor · (.fvar minorFv))) (minfvs ++ [minorFv])
      (.vlam minorFv name ty (d₀.minorType (VLevel.shift pre.length cT.lparams.length)
        (cds₀ ++ cs.map (dIdx, ·)).length dIdx c) .default Mmin) cb' ρp' ρmin'
      (by rw [hdone]; simp) ?_ ?_
    · rw [hzip_step]
      refine (Lean4Lean.List.Forall₂.append_of_left (Lean4Lean.List.Forall₂.length_eq hcs)).2
        ⟨hcs, .cons ?_ .nil⟩
      refine ⟨C', ps, Ds, idx, ⟨hctr, hC'T, hsh, har, htele⟩, ?_⟩
      rw [← hV', ← hU']; exact hout
    · exact {
        setup := hI.setup.modify hsz dIdx fun _ => ⟨rfl, rfl, rfl⟩
        size := by simp [hsz]
        minlen := by simp [hI.minlen]; omega
        tele := by
          have := hI.tele.vlam (fv := minorFv) (name := name) (ty := ty) (bi := .default)
            (ty' := d₀.minorType (VLevel.shift pre.length cT.lparams.length)
              (cds₀ ++ cs.map (dIdx, ·)).length dIdx c)
          simpa [List.zipIdx_append] using this
        lift := by
          have := hI.lift.skip_fvar (minorFv, ty.fvarsList) (.vlam (d₀.minorType
            (VLevel.shift pre.length cT.lparams.length) (cds₀ ++ cs.map (dIdx, ·)).length dIdx c))
          simpa [Lift.skipN_skipN, VLocalDecl.depth, Nat.add_assoc] using this
        sub := hsub'
        ext := hext'
        pred := hP'
        minors := by
          rw [Array.toList_modify, minors_modify _ dIdx (by simp; omega) _
            (fun t ht h => by simpa using hI.later t (by simpa using ht) h), hI.minors]
          simp
        later := fun t ht h => by
          rw [Array.getElem_modify, if_neg (by omega)]
          exact hI.later t (by simpa using ht) h
        minfresh := fun fv hfv => by
          rcases List.mem_append.1 hfv with hfv | hfv
          · exact hI.minfresh fv hfv
          · obtain rfl := List.mem_singleton.1 hfv; exact hfr' }

/-- The block's constructors, with the positions of their types, from per-type lists. -/
def flatCtors (css : List (List VConstructor)) : List (Nat × VConstructor) :=
  (css.zipIdx.map fun (cs, t) => cs.map (t, ·)).flatten

theorem flatCtors_append (css : List (List VConstructor)) (cs : List VConstructor) :
    flatCtors (css ++ [cs]) = flatCtors css ++ cs.map (css.length, ·) := by
  simp [flatCtors, List.zipIdx_append]

theorem flatCtors_filter_length (t : Nat) : ∀ css : List (List VConstructor),
    ((flatCtors css).filter (·.1 = t)).length = (css[t]?.map List.length).getD 0 := by
  intro css
  obtain ⟨L, rfl⟩ : ∃ L, css = L.reverse := ⟨css.reverse, by simp⟩
  induction L with
  | nil => simp [flatCtors]
  | cons cs L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = css at ih ⊢
    rw [flatCtors_append, List.filter_append, List.length_append, ih]
    rcases Nat.lt_trichotomy t css.length with h | rfl | h
    · rw [List.getElem?_append_left h, List.filter_eq_nil_iff.2 (by simp; omega)]; simp
    · rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
      simp [List.filter_map, Function.comp_def]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega),
        List.filter_eq_nil_iff.2 (by simp; omega)]; simp

theorem flatCtors_length : ∀ css : List (List VConstructor),
    (flatCtors css).length = (css.map List.length).sum := by
  intro css
  obtain ⟨L, rfl⟩ : ∃ L, css = L.reverse := ⟨css.reverse, by simp⟩
  induction L with
  | nil => simp [flatCtors]
  | cons cs L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = css at ih ⊢
    rw [flatCtors_append]; simp [ih]

theorem flatCtors_fst_lt : ∀ (css : List (List VConstructor)), ∀ x ∈ flatCtors css, x.1 < css.length := by
  intro css x hx
  simp only [flatCtors, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨⟨cs, t⟩, ht, rfl⟩, hx⟩ := hx
  obtain ⟨cv, -, rfl⟩ := List.mem_map.1 hx
  exact (List.mem_zipIdx' ht).1

theorem flatCtors_filter_lt (i : Nat) : ∀ css : List (List VConstructor),
    (flatCtors css).filter (·.1 < i) = flatCtors (css.take i) := by
  intro css
  obtain ⟨L, rfl⟩ : ∃ L, css = L.reverse := ⟨css.reverse, by simp⟩
  induction L with
  | nil => simp [flatCtors]
  | cons cs L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = css at ih ⊢
    rw [flatCtors_append, List.filter_append, ih]
    rcases Nat.lt_or_ge css.length i with h | h
    · rw [List.take_of_length_le (l := css) (by omega), List.take_of_length_le (by simp; omega),
        List.filter_eq_self.2 (by simp; omega), flatCtors_append]
    · rw [List.take_append_of_le_length h, List.filter_eq_nil_iff.2 (by simp; omega),
        List.append_nil]

theorem flatCtors_zipIdx_filter (i : Nat) : ∀ (css : List (List VConstructor)) (hi : i < css.length),
    (flatCtors css).zipIdx.filter (·.1.1 = i) =
      css[i].zipIdx.map fun (cv, p) => ((i, cv), (flatCtors (css.take i)).length + p) := by
  intro css
  obtain ⟨L, rfl⟩ : ∃ L, css = L.reverse := ⟨css.reverse, by simp⟩
  induction L with
  | nil => intro h; simp at h
  | cons cs L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = css at ih ⊢
    intro hi
    rw [flatCtors_append, List.zipIdx_append, List.filter_append]
    rcases Nat.lt_or_ge i css.length with h | h
    · rw [ih h, List.getElem_append_left h, List.take_append_of_le_length (Nat.le_of_lt h)]
      rw [List.filter_eq_nil_iff.2]; · simp
      intro x hx
      rw [List.zipIdx_eq_map_add, List.zipIdx_map] at hx
      simp only [List.mem_map] at hx
      obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := hx
      simp; omega
    · obtain rfl : i = css.length := by simp at hi; omega
      rw [List.filter_eq_nil_iff.2, List.nil_append]
      · rw [List.getElem_append_right (Nat.le_refl _),
          List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _),
          List.filter_eq_self.2]
        · rw [List.zipIdx_eq_map_add, List.zipIdx_map, List.map_map]; simp
        · intro x hx
          rw [List.zipIdx_eq_map_add, List.zipIdx_map] at hx
          simp only [List.mem_map] at hx
          obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := hx
          simp
      · intro x hx
        have := flatCtors_fst_lt css x.1 (List.fst_mem_of_mem_zipIdx hx)
        simp; omega

theorem CtorsInv.weaken {cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx recInfos cds
    minfvs Mmin cb ρp ρmin}
    (H : CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx recInfos cds minfvs
      Mmin cb ρp ρmin) {dIdx' : Nat} (h : dIdx ≤ dIdx') :
    CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx' recInfos cds minfvs
      Mmin cb ρp ρmin :=
  { H with later := fun t ht h' => H.later t ht (by omega) }

theorem loopInd2.WF [VEnv.Injective] {blockNames : NameSet} {cT : VContext} {X : Name → Prop}
    {pre : List Name} {Mp : TypeChecker.MLCtx} {hMp : Mp.WF cT.venv cT.lparams} {pfvs : List FVarId}
    {params : List VExpr} {stats : InductiveStats} {types : List InductiveType}
    (hNM : NotMentionsOK cT.venv cT.lparams stats types)
    (hBN : ∀ t ∈ types, blockNames.contains t.name)
    {d₀ : VInductDecl} {motfvs : List FVarId} {heads : List (Array Expr × Expr)} {ml : VLevel}
    {P : VContext → Prop}
    (hP : ∀ cb name ty ty' bi h1 h2, P cb → P (cb.push name ty ty' bi h1 h2))
    {VB : VEnv} {UB : Nat}
    (hPV : ∀ cb, P cb → cb.venv = VB ∧ cb.lparams = pre ++ cT.lparams ∧ cb.lparams.length = UB)
    (hCle : cT.venv ≤ VB)
    (hPB : d₀.BlockFacts VB UB (VLevel.shift pre.length cT.lparams.length))
    (hshape : ∀ t (ht : t < types.length), ∀ ct ∈ types[t].ctors, ∃ C' ps Ds idx,
      CtorShape cT params types t ht ct C' ps Ds idx ∧
      VB.constants ct.name = some ⟨cT.lparams.length, C'⟩)
    {k : Array RecInfo → M α} {Q}
    (H : ∀ recInfos css minfvs Mmin cb ρp ρmin,
      CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P types.length recInfos
        (flatCtors css) minfvs Mmin cb ρp ρmin →
      css.length = types.length →
      (∀ t (ht : t < types.length) (h' : t < css.length),
        List.Forall₂ (fun (p : Constructor × CtorData) c =>
            CtorDone cT pre Mp params types stats d₀ VB UB t ht p.1 p.2 c)
          (types[t].ctors.zip stats.ctors[t]!.toList) css[t]) →
      WF cb (k recInfos) Q) :
    ∀ n dIdx css recInfos minfvs Mmin cb ρp ρmin, dIdx + n = types.length →
      css.length = dIdx →
      (∀ t (ht : t < types.length) (h' : t < css.length),
        List.Forall₂ (fun (p : Constructor × CtorData) c =>
            CtorDone cT pre Mp params types stats d₀ VB UB t ht p.1 p.2 c)
          (types[t].ctors.zip stats.ctors[t]!.toList) css[t]) →
      CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx recInfos
        (flatCtors css) minfvs Mmin cb ρp ρmin →
      (∀ t (ht : t < recInfos.size), dIdx ≤ t → recInfos[t].minors = #[]) →
      WF cb (mkRecInfos.loopInd2 stats blockNames types.toArray dIdx recInfos k) Q := by
  intro n
  induction n with
  | zero =>
    intro dIdx css recInfos minfvs Mmin cb ρp ρmin hn hcl hcs hI _
    rw [mkRecInfos.loopInd2, dif_neg (by simp; omega)]
    exact H _ _ _ _ _ _ _ (hI.weaken (by omega)) (by omega) hcs
  | succ n ih =>
    intro dIdx css recInfos minfvs Mmin cb ρp ρmin hn hcl hcs hI hlater
    have hd : dIdx < types.length := by omega
    rw [mkRecInfos.loopInd2, dif_pos (by simp; omega)]
    simp only [List.getElem_toArray]
    have hI0 : CtorsInv cT X pre Mp hMp pfvs params stats types d₀ motfvs heads ml P dIdx recInfos
        (flatCtors css ++ ([] : List VConstructor).map (dIdx, ·)) minfvs Mmin cb ρp ρmin := by
      simpa using hI
    refine loopCtors.WF hNM hBN hP hPV hCle hPB hd (hshape dIdx hd) ?_ types[dIdx].ctors [] []
      recInfos minfvs Mmin cb ρp ρmin (by simp) .nil hI0
    intro recInfos' cs minfvs' Mmin' cb' ρp' ρmin' hI' hcs'
    refine ih (dIdx + 1) (css ++ [cs]) recInfos' minfvs' Mmin' cb' ρp' ρmin' (by omega)
      (by simp [hcl]) ?_ ?_ ?_
    · intro t ht h'
      rcases Nat.lt_or_ge t css.length with h1 | h1
      · rw [List.getElem_append_left h1]; exact hcs t ht h1
      · obtain rfl : t = css.length := by simp at h'; omega
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        subst hcl; exact hcs'
    · rw [flatCtors_append, hcl]; exact hI'.weaken (by omega)
    · intro t ht h
      exact hI'.later t ht (by omega)

end AddInductive
end Lean4Lean
