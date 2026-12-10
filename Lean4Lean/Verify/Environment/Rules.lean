import Lean4Lean.Verify.Environment.Minors

/-!
# The recursor rules' right-hand sides

`mkRecRules` builds each rule's right-hand side by abstracting the parameters, motives, minor
premises and the constructor's fields over the minor premise applied to the fields and to the
inductive hypotheses' values, each a lambda over the pieces `mkRecInfos` recorded. These lemmas
translate such terms under bound variables, the binders the pieces were abstracted over.
-/

namespace Lean4Lean
open Lean hiding Environment Exception
open Kernel

namespace AddInductive

theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.fvars_tr_bv {env : VEnv} {Us : List Name}
    {m : TypeChecker.MLCtx} {fvs : List FVarId} {tys : List VExpr} (h : m.IsTele fvs tys)
    (hnd : fvs.Nodup) (xs : List VExpr) :
    List.Forall₂ (TrExprS env Us (bvCtx xs ++ m.vlctx)) (fvs.map .fvar)
      (VExpr.bvars fvs.length xs.length) := by
  refine List.forall₂_of_getElem? (by simp [VExpr.bvars]) fun j a b ha hb => ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
  obtain ⟨fv, hfv, rfl⟩ := ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hfv
  have hb' : b = .bvar (fvs.length - 1 - j + xs.length) := by
    have hj' : j < (List.range fvs.length).reverse.length := by simpa using hj
    simp only [VExpr.bvars, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some,
      Option.some.injEq, List.getElem_reverse, List.getElem_range] at hb
    rw [← hb]; congr 1; simp
  subst hb'
  obtain ⟨A', hA'⟩ := find?_bvCtx_fvar xs (h.find?_fvar hnd hj)
  exact .fvar hA'

/-- Each argument of a typed application is typed. -/
theorem appN_arg_wf {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) {f : VExpr} {as : List VExpr} (h : (f.appN as).WF env U Γ) :
    ∀ a ∈ as, a.WF env U Γ := by
  intro a ha
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have := VExpr.appN_wf_prefix henv hΓ (as := s ++ [a]) (bs := t) (by simpa using h)
  rw [VExpr.appN_append_singleton] at this
  obtain ⟨_, _, -, h2⟩ := this.app_inv henv hΓ
  exact ⟨_, h2⟩

/-- Translating `mapIHConclusion` when building `Expr.lam` (an inductive hypothesis value in an
iota rule's right-hand side). -/
theorem mapIHConclusion_tr_lam [VEnv.Injective] {env : VEnv} {Us : List Name} (henv : env.WF)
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
      (VExpr.lams (xs.drop ys.length)
        (.app (.appN headV (is.map fun e => (e.instL sh).lift' (ρ.consN (ys.length + As.length))))
          (.appN (.bvar (ys.length + As.length + p)) (VExpr.bvars (ys.length + As.length) 0)))).WF
        env Us.length (bvCtx (xs.take ys.length) ++ V.vlctx).toCtx →
      TrExprS env Us (bvCtx (xs.take ys.length) ++ V.vlctx)
        (mkRecInfos.mapIHConclusion stats (.fvar fvk) Expr.lam mkHead uiTy ys.length)
        (.lams (xs.drop ys.length)
          (.app (.appN headV (is.map fun e => (e.instL sh).lift' (ρ.consN (ys.length + As.length))))
            (.appN (.bvar (ys.length + As.length + p)) (VExpr.bvars (ys.length + As.length) 0)))) := by
  intro uiTy
  induction uiTy with
  | forallE name dom body bi _ ih =>
    intro ys As sh xs htr hrec hΔ hHeadTr hWF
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
      rw [hxs_drop, VExpr.lams] at hWF ⊢
      obtain ⟨hAT, hBWF⟩ := VExpr.WF.lam_inv henv.ordered hΔ.toCtx hWF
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
          rw [heq]; exact hBWF)
      simp only [hxs_eq, List.length_append, List.length_singleton] at hih
      rw [hxs_take1, bvCtx_snoc, List.cons_append] at hih
      have heq : ys.length + 1 + As'.length = ys.length + (A :: As').length := by simp; omega
      rw [heq] at hih
      simp only [mkRecInfos.mapIHConclusion]
      exact .lam hAT hdom' hih
  | _ =>
    intro ys As sh xs htr hrec hΔ hHeadTr hWF
    have hleaf : ∀ (t : Expr),
        (∀ n d b bi, t ≠ .forallE n d b bi) →
        TrExprS cT.venv cT.lparams (bvCtx ys ++ Mk.vlctx) t
          (.foralls As (.appN (.const types[j].name (VLevel.params cT.lparams.length))
            (VExpr.bvars pfvs.length (k₀ + ys.length + As.length) ++ is))) →
        isValidIndApp? stats t = some j →
        TrExprS env Us (bvCtx (xs.take ys.length) ++ V.vlctx)
          ((mkHead (getIIndices stats t).1 (getIIndices stats t).2).app
            (mkAppN (.fvar fvk) (Array.ofFn fun i : Fin ys.length => Expr.bvar (ys.length - 1 - i.1))))
          (.lams (xs.drop ys.length)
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
        simp only [VExpr.foralls, List.length_nil, Nat.add_zero] at hEeq hWF ⊢
        have hisEq : is' = is := (List.append_cancel_left (VExpr.appN_const_inj hEeq)).symm
        subst hisEq
        have hxs_eq : xs = ys.zipIdx.map fun (B, i) => (B.instL sh).lift' (ρ.consN i) := by
          simp [xs]
        have hxl : xs.length = ys.length := by rw [hxs_eq]; simp
        have htake : xs.take ys.length = xs := List.take_of_length_le (by omega)
        have hdrop : xs.drop ys.length = [] := List.drop_eq_nil_of_le (by omega)
        rw [htake] at hΔ
        rw [htake, hdrop] at hWF ⊢
        simp only [VExpr.lams] at hWF ⊢
        have hΓ := hΔ.toCtx
        obtain ⟨_, _, hF, ha⟩ := VExpr.WF.app_inv henv.ordered hΓ hWF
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
          have h := TrExprS.mkAppN_of_wf henv.ordered hΓ (.fvar hA') hbvars ⟨_, ha⟩
          rwa [← ofFn_bvar_toList ys.length, Array.toArray_toList] at h
        exact .app hF ha hfun harg
    all_goals
      simp only [mkRecInfos.mapIHConclusion]
      exact hleaf _ (by intro _ _ _ _ h; cases h) htr hrec

/-- The iota rule's value of the inductive hypothesis for the `k`th field, of view `ra`, the
recursor being `rc`: below the `n` parameters, `T` motives, `C` minor premises and `m` fields. -/
def ihRhs (ls : List VLevel) (n T C m k : Nat) (rc : VExpr) (ra : VRecArg) : VExpr :=
  .lams (ra.binders.zipIdx.map fun (A, i) => (A.instL ls).reseat (T + C) k m 0 i) <| .app
    (.appN rc (VExpr.bvars n (T + C + m + ra.binders.length) ++
      VExpr.bvars T (C + m + ra.binders.length) ++ VExpr.bvars C (m + ra.binders.length) ++
      ra.indices.map fun e => (e.instL ls).reseat (T + C) k m 0 ra.binders.length))
    (.appN (.bvar (ra.binders.length + (m - 1 - k))) (VExpr.bvars ra.binders.length 0))

/-- `mapIHConclusion_tr_lam` for the recursor applied to the parameters, motives and minor premises,
in a view `V` of the kernel's context holding them and the fields, into which the small context `Mf`
of the parameters and fields lifts past the motives and minor premises. -/
theorem ihRhs_tr [VEnv.Injective] {env : VEnv} {Us : List Name} (henv : env.WF)
    {V : TypeChecker.MLCtx} (hV : V.WF env Us) {cT : VContext} {pre : List Name}
    (hpre : ∀ u ∈ pre, u ∉ cT.lparams) (hUs : Us = pre ++ cT.lparams) (hle : cT.venv ≤ env)
    {stats : InductiveStats} {types : List InductiveType}
    {pfvs motfvs minfvs fvs : List FVarId} {tys : List VExpr}
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = cT.lparams.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    (hLp : cT.lparams.Nodup)
    (hVT : V.IsTele (pfvs ++ motfvs ++ minfvs ++ fvs) tys)
    {Mf : TypeChecker.MLCtx} {ptys ftys : List VExpr}
    (hMfT : Mf.IsTele (pfvs ++ fvs) (ptys ++ ftys)) (hfl : ftys.length = fvs.length)
    (W : VLCtx.FVLift' (Mf.instL (VLevel.shift pre.length cT.lparams.length)).vlctx V.vlctx 0
      ((Lift.skipN .refl (motfvs.length + minfvs.length)).consN fvs.length) 0)
    {k : Nat} (hk : k < fvs.length) (hk' : fvs.length - k ≤ Mf.length)
    (hPA : ParamsAt (Mf.dropN (fvs.length - k) hk').vlctx k pfvs)
    {uiTy : Expr} {ra : VRecArg} (hj_lt : ra.typeIdx < types.length)
    (htrUi : TrExprS cT.venv cT.lparams (Mf.dropN (fvs.length - k) hk').vlctx uiTy
      (.foralls ra.binders (.appN (.const types[ra.typeIdx].name (VLevel.params cT.lparams.length))
        (VExpr.bvars pfvs.length (k + ra.binders.length) ++ ra.indices))))
    (hrecUi : recArgIdx? stats uiTy = some ra.typeIdx)
    {mkHead : Nat → Array Expr → Expr} {name : Name} {lvls : List Level} {rc : VExpr}
    (hHead : ∀ args, mkHead ra.typeIdx args =
      mkAppN (mkAppN (mkAppN (mkAppN (.const name lvls) (pfvs.map .fvar).toArray)
        (motfvs.map .fvar).toArray) (minfvs.map .fvar).toArray) args)
    (hc : ∀ Δ, TrExprS env Us Δ (.const name lvls) rc)
    (hwf : (ihRhs (VLevel.shift pre.length cT.lparams.length) pfvs.length motfvs.length
      minfvs.length fvs.length k rc ra).WF env Us.length V.vlctx.toCtx) :
    TrExprS env Us V.vlctx
      (mkRecInfos.mapIHConclusion stats (.fvar fvs[k]) Expr.lam mkHead uiTy 0)
      (ihRhs (VLevel.shift pre.length cT.lparams.length) pfvs.length motfvs.length
        minfvs.length fvs.length k rc ra) := by
  generalize hsh : VLevel.shift pre.length cT.lparams.length = sh at *
  have hnd : (pfvs ++ motfvs ++ minfvs ++ fvs).Nodup := by
    have := hV.tr.wf.fvars_nodup; rw [hVT.fvars] at this; exact List.nodup_reverse.1 this
  -- the small context of the parameters and the fields before the `k`th
  have hMfT' := hMfT.instL sh
  rw [show pfvs ++ fvs = (pfvs ++ fvs.take k) ++ fvs.drop k by simp,
    show (ptys ++ ftys).map (·.instL sh) =
      (ptys.map (·.instL sh) ++ (ftys.map (·.instL sh)).take k) ++
        (ftys.map (·.instL sh)).drop k by simp] at hMfT'
  have W1 := hMfT'.fvlift_top (fvs.length - k) (by simp) (by simp [hfl])
    (by rw [TypeChecker.MLCtx.length_instL]; exact hk')
  rw [TypeChecker.MLCtx.dropN_instL _ _ _ hk'] at W1
  have W₀ : VLCtx.FVLift' ((Mf.dropN (fvs.length - k) hk').instL sh).vlctx V.vlctx 0
      (reseatLift (motfvs.length + minfvs.length) k fvs.length 0) 0 := W1.comp W
  -- the field
  have hj : pfvs.length + motfvs.length + minfvs.length + k <
      (pfvs ++ motfvs ++ minfvs ++ fvs).length := by simp; omega
  have hfk := hVT.find?_fvar hnd hj
  have hget : (pfvs ++ motfvs ++ minfvs ++ fvs)[pfvs.length + motfvs.length + minfvs.length + k]'hj
      = fvs[k] := by
    rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
  have hpos : (pfvs ++ motfvs ++ minfvs ++ fvs).length - 1 -
      (pfvs.length + motfvs.length + minfvs.length + k) = fvs.length - 1 - k := by simp; omega
  rw [hget, hpos] at hfk
  -- the recursor applied to the parameters, motives and minor premises
  generalize hxs : (ra.binders.zipIdx.map fun (B, i) =>
    (B.instL sh).lift' ((reseatLift (motfvs.length + minfvs.length) k fvs.length 0).consN i)) = xs
  have hxl : xs.length = ra.binders.length := by rw [← hxs]; simp
  have hall := hVT.fvars_tr_bv (env := env) (Us := Us) hnd xs
  have hb : VExpr.bvars (pfvs ++ motfvs ++ minfvs ++ fvs).length xs.length =
      VExpr.bvars pfvs.length (motfvs.length + minfvs.length + fvs.length + xs.length) ++
        VExpr.bvars motfvs.length (minfvs.length + fvs.length + xs.length) ++
        VExpr.bvars minfvs.length (fvs.length + xs.length) ++
        VExpr.bvars fvs.length xs.length := by
    rw [show (pfvs ++ motfvs ++ minfvs ++ fvs).length =
      pfvs.length + (motfvs.length + (minfvs.length + fvs.length)) by
        simp only [List.length_append]; omega]
    rw [← VExpr.bvars_append pfvs.length, ← VExpr.bvars_append motfvs.length,
      ← VExpr.bvars_append minfvs.length]
    simp only [List.append_assoc, Nat.add_assoc]
  rw [hb, List.map_append, List.map_append, List.map_append] at hall
  have hargs := List.Forall₂.take_append (by simp [VExpr.bvars]) hall
  rw [← List.map_append, ← List.map_append] at hargs
  have hspec : ihRhs sh pfvs.length motfvs.length minfvs.length fvs.length k rc ra =
      VExpr.lams xs (.app (.appN (.appN rc
        (VExpr.bvars pfvs.length (motfvs.length + minfvs.length + fvs.length + xs.length) ++
          VExpr.bvars motfvs.length (minfvs.length + fvs.length + xs.length) ++
          VExpr.bvars minfvs.length (fvs.length + xs.length)))
        (ra.indices.map fun e => (e.instL sh).lift'
          ((reseatLift (motfvs.length + minfvs.length) k fvs.length 0).consN ra.binders.length)))
        (.appN (.bvar (ra.binders.length + (fvs.length - 1 - k))) (VExpr.bvars ra.binders.length 0)))
      := by
    simp only [ihRhs, ← hxs, lift'_reseatLift, VExpr.appN_append, List.length_map,
      List.length_zipIdx]
  rw [hspec] at hwf ⊢
  -- the recursor's application is typed under the binders
  have hΓ := hV.tr.wf
  obtain ⟨hΔ, hbwf⟩ := bvCtx_wf_of_lams henv.ordered xs hΓ hwf
  obtain ⟨_, _, hF, -⟩ := hbwf.app_inv henv.ordered hΔ.toCtx
  rw [← VExpr.appN_append] at hF
  have hRwf := VExpr.appN_wf_prefix henv.ordered hΔ.toCtx ⟨_, hF⟩
  have hrec := TrExprS.mkAppN_of_wf henv.ordered hΔ.toCtx (hc _) hargs hRwf
  simp only [List.map_append] at hrec
  have hrecE : mkAppN (mkAppN (mkAppN (.const name lvls) (pfvs.map .fvar).toArray)
      (motfvs.map .fvar).toArray) (minfvs.map .fvar).toArray =
      mkAppN (.const name lvls)
        (pfvs.map Expr.fvar ++ motfvs.map Expr.fvar ++ minfvs.map Expr.fvar).toArray := by
    simp [mkAppN_append]
  rw [← hrecE] at hrec
  subst hsh
  have hres := mapIHConclusion_tr_lam henv hpre hUs hle hpar hlev hind hLp hPA W₀ hfk hj_lt hHead
    uiTy [] ra.binders (by simpa using htrUi) hrecUi (by simpa using hΓ)
    (by simpa [← hxs] using hrec) (by simpa [← hxs] using hwf)
  simpa [← hxs] using hres

theorem _root_.List.Forall₂.length_flatten {R : List α → List β → Prop}
    (hR : ∀ a b, R a b → a.length = b.length) :
    ∀ {l₁ : List (List α)} {l₂ : List (List β)}, List.Forall₂ R l₁ l₂ →
      l₁.flatten.length = l₂.flatten.length
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [hR _ _ h, List.Forall₂.length_flatten hR t]

theorem mkLambda_agree {lctx₁ lctx₂ : LocalContext} {xs : List FVarId} {b : Expr}
    (H : ∀ x ∈ xs, (lctx₂.find? x).map LocalDecl.erase = (lctx₁.find? x).map LocalDecl.erase) :
    lctx₂.mkLambda ⟨xs.map .fvar⟩ b = lctx₁.mkLambda ⟨xs.map .fvar⟩ b := by
  rw [LocalContext.mkLambda, LocalContext.mkLambda, LocalContext.mkBinding_eq,
    LocalContext.mkBinding_eq, TypeChecker.mkBindingList_agree H]

theorem _root_.Lean4Lean.TypeChecker.MLCtx.mkLambda'_isTele : ∀ (n : Nat) {m : TypeChecker.MLCtx}
    {fvs₂ : List FVarId} {tys₂ : List VExpr} {fvs₁ tys₁}, fvs₂.length = n →
    m.IsTele (fvs₁ ++ fvs₂) (tys₁ ++ tys₂) → fvs₂.length = tys₂.length → ∀ X hk,
    m.mkLambda' fvs₂.length hk X = .lams tys₂ X
  | 0, _, fvs₂, tys₂, _, _, hn, _, hlen, _, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm; rfl
  | n + 1, m, fvs₂, tys₂, fvs₁, tys₁, hn, h, hlen, X, hk => by
    obtain ⟨tys₂, ty, rfl⟩ : ∃ a b, tys₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat tys₂).resolve_left (by rintro rfl; simp_all)
    obtain ⟨fvs₂, fv, rfl⟩ : ∃ a b, fvs₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat fvs₂).resolve_left (by rintro rfl; simp at hn)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen hn
    rw [← List.append_assoc, ← List.append_assoc] at h
    obtain ⟨name, ty', bi, m', rfl, h'⟩ := h.snoc_inv
    simp only [List.length_append, List.length_singleton, TypeChecker.MLCtx.mkLambda']
    rw [TypeChecker.MLCtx.mkLambda'_isTele n hn h' hlen, VExpr.lams_append]; rfl

/-- `mkLambda` over the top variables of a telescope context, the kernel's local context
declaring them as the view does. -/
theorem mkLambda_tele {lctx : LocalContext} {env : VEnv} {Us : List Name} {E : TypeChecker.MLCtx}
    (henv : env.WF) (hwf : E.WF env Us)
    {fvs₁ fvs₂ : List FVarId} {tys₁ tys₂ : List VExpr} (hT : E.IsTele (fvs₁ ++ fvs₂) (tys₁ ++ tys₂))
    (hlen : fvs₂.length = tys₂.length)
    (hag : ∀ x ∈ fvs₂, (lctx.find? x).map LocalDecl.erase = (E.lctx.find? x).map LocalDecl.erase)
    {e : Expr} {e' ty : VExpr} (he : TrExprS env Us E.vlctx e e')
    (hety : env.HasType Us.length E.vlctx.toCtx e' ty) :
    ∃ hk, lctx.mkLambda (fvs₂.map .fvar).toArray e = E.mkLambda fvs₂.length hk e ∧
      TrExprS env Us (E.dropN fvs₂.length hk).vlctx (E.mkLambda fvs₂.length hk e)
        (.lams tys₂ e') ∧
      env.HasType Us.length (E.dropN fvs₂.length hk).vlctx.toCtx (.lams tys₂ e')
        (.foralls tys₂ ty) := by
  have hk : fvs₂.length ≤ E.length := by rw [hT.length]; simp
  refine ⟨hk, ?_, ?_⟩
  · have h1 := mkLambda_agree (b := e) hag
    have h2 := hwf.mkLambda_eq (arr := (fvs₂.map .fvar).toArray) (e := e) fvs₂.length hk (by
      rw [hT.fvarRevList fvs₂.length rfl hk]; simp [List.map_reverse])
      (E.noBV ▸ he.closed).looseBVarRange_zero
    exact h1.trans h2
  · have := hwf.mkLambda_trS henv he hety fvs₂.length hk
    rwa [TypeChecker.MLCtx.mkLambda'_isTele fvs₂.length rfl hT hlen,
      TypeChecker.MLCtx.mkForall'_isTele fvs₂.length rfl hT hlen] at this

/-- Nested `mkLambda`s over consecutive segments of the top of a telescope context. -/
theorem mkLambda_nest {env : VEnv} {Us : List Name} (henv : env.WF) {lctx : LocalContext} :
    ∀ (segs : List (List FVarId)) (tyss : List (List VExpr)) {E : TypeChecker.MLCtx}
    {Bfvs : List FVarId} {Btys : List VExpr}, E.WF env Us →
    E.IsTele (Bfvs ++ segs.flatten) (Btys ++ tyss.flatten) →
    List.Forall₂ (fun (s : List FVarId) (t : List VExpr) => s.length = t.length) segs tyss →
    (∀ x ∈ segs.flatten, (lctx.find? x).map LocalDecl.erase =
      (E.lctx.find? x).map LocalDecl.erase) →
    ∀ {e : Expr} {e' ty : VExpr}, TrExprS env Us E.vlctx e e' →
      env.HasType Us.length E.vlctx.toCtx e' ty →
    ∃ hk : segs.flatten.length ≤ E.length,
      TrExprS env Us (E.dropN segs.flatten.length hk).vlctx
        (segs.foldr (fun s acc => lctx.mkLambda (s.map .fvar).toArray acc) e)
        (.lams tyss.flatten e') ∧
      env.HasType Us.length (E.dropN segs.flatten.length hk).vlctx.toCtx (.lams tyss.flatten e')
        (.foralls tyss.flatten ty)
  | [], [], _, _, _, _, _, _, _, _, _, _, he, hety => ⟨Nat.zero_le _, he, hety⟩
  | s :: segs, t :: tyss, E, Bfvs, Btys, hE, hT, .cons hl hrest, hag, e, e', ty, he, hety => by
    have hT' : E.IsTele ((Bfvs ++ s) ++ segs.flatten) ((Btys ++ t) ++ tyss.flatten) := by
      simpa using hT
    obtain ⟨hk₁, tr₁, ty₁⟩ := mkLambda_nest henv (lctx := lctx) segs tyss hE hT' hrest
      (fun x hx => hag x (by simp only [List.flatten_cons]; exact List.mem_append_right _ hx))
      he hety
    have hrl : segs.flatten.length = tyss.flatten.length :=
      List.Forall₂.length_flatten (fun _ _ h => h) hrest
    obtain ⟨-, -, -, -, hT₁⟩ := hT'.vlctx_split segs.flatten.length rfl hrl hk₁
    have hE₁ := hE.dropN _ hk₁
    obtain ⟨hk₂, eq₂, tr₂, ty₂⟩ := mkLambda_tele (lctx := lctx) henv hE₁ hT₁ hl
      (fun x hx => by
        rw [hag x (by simp only [List.flatten_cons]; exact List.mem_append_left _ hx)]
        rw [hE.find?_dropN _ hk₁ (by rw [hT₁.fvars]; simp [hx])]) tr₁ ty₁
    have hlen : (s :: segs).flatten.length = segs.flatten.length + s.length := by
      rw [List.flatten_cons, List.length_append, Nat.add_comm]
    have hk' : segs.flatten.length + s.length ≤ E.length := by
      have := TypeChecker.MLCtx.length_dropN E _ hk₁; omega
    have hk : (s :: segs).flatten.length ≤ E.length := hlen ▸ hk'
    have e₂ : (E.dropN segs.flatten.length hk₁).dropN s.length hk₂ =
        E.dropN (s :: segs).flatten.length hk := by
      rw [TypeChecker.MLCtx.dropN_dropN E _ _ hk₁ hk₂ hk']
      exact TypeChecker.MLCtx.dropN_congr hlen.symm _ _
    refine ⟨hk, ?_, ?_⟩
    · rw [← e₂]
      simp only [List.foldr_cons, List.flatten_cons, VExpr.lams_append]
      rw [eq₂]; exact tr₂
    · rw [← e₂]
      simp only [List.flatten_cons, VExpr.lams_append, VExpr.foralls_append]
      exact ty₂

theorem _root_.List.Forall₂.and_mem_right {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a b => R a b ∧ b ∈ l₂) l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨h, .head _⟩
    (Lean4Lean.List.Forall₂.imp (fun _ _ h => ⟨h.1, .tail _ h.2⟩) t.and_mem_right)

/-- An iota rule's right-hand side: the minor premise applied to the fields and to each inductive
hypothesis' value. -/
theorem iotaRule_rhs (d : VInductDecl) (ls : List VLevel) (v : VLevel) (recLs : List VLevel)
    (q j : Nat) (c : VConstructor) :
    (d.iotaRule ls v recLs q j c).rhs =
      .lams (d.recBinders ls v ++
          VExpr.liftTele (d.allTypes.length + d.allCtors.length) (c.fields.map (·.type.instL ls)))
        (.appN (.bvar (c.fields.length + (d.allCtors.length - 1 - q)))
          (VExpr.bvars c.fields.length 0 ++ c.recFields.map fun (k, ra) =>
            ihRhs ls d.params.length d.allTypes.length d.allCtors.length c.fields.length k
              (d.recConst recLs ra.typeIdx) ra)) := rfl

/-- The recursor's universe levels, as the kernel writes them, are its level parameters. -/
theorem getRecLevels_tr {Us pre : List Name} {elimLevel : Level} {levels : List Level}
    (hlev : levels = Us.map .param) (hpnd : (pre ++ Us).Nodup)
    (h : (elimLevel = .zero ∧ pre = []) ∨ ∃ u, elimLevel = .param u ∧ pre = [u]) :
    (getRecLevels elimLevel levels).mapM (VLevel.ofLevel (pre ++ Us)) =
      some (VLevel.params (pre ++ Us).length) := by
  subst hlev
  rcases h with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  · have := mapM_ofLevel_params (Us := Us) [] hpnd
    simp only [getRecLevels, Level.isParam, Bool.false_eq_true, ↓reduceIte] at this ⊢
    rw [this]; simp [VLevel.params]
  · have h1 : VLevel.ofLevel ([u] ++ Us) (.param u) = some (.param 0) := by
      simp [VLevel.ofLevel]
    have := mapM_ofLevel_params (Us := Us) [u] hpnd
    simp only [getRecLevels, Level.isParam, ↓reduceIte, List.mapM_cons, h1, this]
    simp [VLevel.params, List.range_succ_eq_map, Function.comp_def]

end AddInductive
end Lean4Lean
