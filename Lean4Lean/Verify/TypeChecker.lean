import Lean4Lean.Verify.TypeChecker.InferType
import Lean4Lean.Verify.TypeChecker.WHNF
import Lean4Lean.Verify.TypeChecker.IsDefEq
import Lean4Lean.Verify.Support.EnvSupp

namespace Lean4Lean

open Lean hiding Environment Exception
open Kernel

structure VEnvs where
  venv : DefinitionSafety → VEnv

structure VEnvs.WF (env : Environment) (ves : VEnvs) where
  tr : TrEnv safety env (ves.venv safety)
  hasPrimitives : VEnv.HasPrimitives (ves.venv safety)
  safePrimitives : env.find? n = some ci →
    Environment.primitives.contains n → ci.safety = .safe ∧ ci.levelParams = []
  mono : safety ≤ safety' → ves.venv safety' ≤ ves.venv safety

/-- Assemble a `VEnvs` from a pointwise existential. `DefinitionSafety` has three elements, so
this is a finite case split rather than an appeal to choice -- the name records what it replaces. -/
theorem VEnvs.axiom_of_choice {P : DefinitionSafety → VEnv → Prop} (H : ∀ sf, ∃ x, P sf x) :
    ∃ x : VEnvs, ∀ sf, P sf (x.venv sf) := by
  have ⟨x1, _⟩ := H .safe; have ⟨x2, _⟩ := H .partial; have ⟨x3, _⟩ := H .unsafe
  exact ⟨⟨fun | .safe => x1 | .partial => x2 | .unsafe => x3⟩, by rintro ⟨⟩ <;> assumption⟩

/-- A model of `env` at a *single* safety level, which is all the type checker consumes.

`VEnvs.WF` bundles one of these at every level, but not every environment the checker runs
against admits that: while a `partial` mutual block is being checked its members are present
as axioms tagged `safe` (an `AxiomVal` cannot be tagged `partial`), and their types were only
checked at `partial`, so there is no `safe`-level model of that environment. -/
structure VEnvAt (env : Environment) (safety : DefinitionSafety) (venv : VEnv) : Prop where
  tr : TrEnv safety env venv
  hasPrimitives : VEnv.HasPrimitives venv
  safePrimitives : env.find? n = some ci →
    Environment.primitives.contains n → ci.safety = .safe ∧ ci.levelParams = []
  /-- The environment's declarations mention no free variables, and only their own level
  parameters. -/
  envClosed : ∀ n ci, env.find? n = some ci → ci.SuppIn fun _ => True

theorem VEnvs.WF.toVEnvAt [VEnv.Injective] {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (safety : DefinitionSafety) : VEnvAt env safety (ves.venv safety) where
  tr := wf.tr
  hasPrimitives := wf.hasPrimitives
  safePrimitives := wf.safePrimitives
  envClosed := (wf.tr (safety := .unsafe)).suppIn_true

namespace TypeChecker
open Inner

theorem whnf'_forallE {m : Methods} {c : VContext} {s : VState} :
    ∀ {e : Expr}, e.consumeMData = .forallE n ty body bi →
      M.WF c s (whnf' e m) fun e₁ _ => e₁ = .forallE n ty body bi
  | .mdata _ e, h => by unfold whnf'; exact whnf'_forallE (e := e) h
  | .forallE .., h => by cases h; unfold whnf'; exact M.WF.pure rfl
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .app .., h | .lam .., h
  | .letE .., h | .lit _, h | .proj .., h => by cases h

theorem Methods.withFuel.WF [VEnv.Injective] : ∀ {n}, (withFuel n).WF
  | 0 =>
    { ss := withFuel.SS 0
      isDefEqCore _ _ := .throw
      whnfCore _ := .throw
      whnf _ := .throw
      whnf_forallE _ := .throw
      inferType _ _ := .throw }
  | n + 1 =>
    have := withFuel.WF (n := n)
    { ss := withFuel.SS (n + 1)
      isDefEqCore h1 h2 := isDefEqCore'.WF h1 h2 _ this
      whnfCore h1 := whnfCore'.WF h1 _ this
      whnf h1 := whnf'.WF h1 _ this
      whnf_forallE h := whnf'_forallE h
      inferType h1 h2 := inferType'.WF h1 h2 _ this }

theorem RecM.WF.run [VEnv.Injective] {x : RecM α} (H : x.WF c s Q) : (RecM.run x).WF c s Q :=
  H _ Methods.withFuel.WF

def VContext.mk1 {env : Environment} {safety : DefinitionSafety} {venv : VEnv}
    (wf : VEnvAt env safety venv) (lparams : List Name := [])
    (fuel : FuelConfig := {}) : VContext where
  env; safety; lparams; fuel; venv
  hasPrimitives := wf.hasPrimitives
  safePrimitives := wf.safePrimitives
  trenv := wf.tr
  mlctx := .nil
  mlctx_wf := trivial
  lctx_eq := rfl

def VContext.mk' [VEnv.Injective] {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (safety : DefinitionSafety := .safe) (lparams : List Name := [])
    (fuel : FuelConfig := {}) : VContext := .mk1 (wf.toVEnvAt safety) lparams fuel

/-- The empty state is well formed in any context whose environment's declarations mention no
free variables and which sets nothing aside. -/
theorem VState.WF.emptyOf [VEnv.Injective] (c : VContext)
    (hcl : ∀ n ci, c.env.find? n = some ci → ci.SuppIn fun _ => True)
    (hc : c.ceiling = none) : VState.WF c {} where
  trctx := c.mlctx_wf.tr
  supp := {
    lctxWF := c.lctx_eq ▸ c.mlctx_wf.tr.1
    wellScoped := c.lctx_eq ▸ MLCtx.WF.wellScoped c.Ewf c.mlctx_wf
    envClosed := hcl
    inferTypeI := by simp
    inferTypeC := by simp
    whnfCore := by simp
    whnf := by simp
    unfold := by simp }
  ectx := .empty_nil
  pairs_wf := .empty
  inferTypeI_wf := .empty
  inferTypeC_wf := .empty
  whnfCore_wf := .empty
  whnf_wf := .empty
  ids_made := ⟨.empty, .empty, .empty, .empty, .empty⟩
  unfold_wf _ := by simp
  shape := hc ▸ .nil
  ceil_lt _ h := by rw [hc] at h; cases h

theorem VState.WF.empty1 [VEnv.Injective] {env : Environment} {safety : DefinitionSafety} {venv : VEnv}
    {wf : VEnvAt env safety venv} {lparams : List Name} {fuel : FuelConfig} :
    VState.WF (.mk1 wf lparams fuel) {} :=
  .emptyOf _ wf.envClosed rfl

theorem VState.WF.empty [VEnv.Injective] {env : Environment} {ves : VEnvs} {wf : ves.WF env}
    {safety : DefinitionSafety} {lparams : List Name} {fuel : FuelConfig} :
    VState.WF (.mk' wf safety lparams fuel) {} := by
  unfold VContext.mk'; exact .empty1

theorem M.WF.run1 [VEnv.Injective] {env : Environment} {venv : VEnv} (wf : VEnvAt env safety venv)
    {x : M α} {Q} (H : x.WF (.mk1 wf lparams fuel) {} fun a _ => Q a) :
    (M.run env safety {} lparams fuel x).WF Q := by
  intro a eq
  simp [M.run, Functor.map, Except.map] at eq
  split at eq <;> cases eq; rename_i eq
  let ⟨_, _, _, _, H⟩ := H .empty1 _ _ eq
  exact H

theorem M.WF.run [VEnv.Injective] {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    {x : M α} {Q} (H : x.WF (.mk' wf safety lparams fuel) {} fun a _ => Q a) :
    (M.run env safety {} lparams fuel x).WF Q := by
  unfold VContext.mk' at H; exact M.WF.run1 _ H

/-- Loop invariant rule for `for x in xs do ...`. `Inv` is indexed by the list still to be
processed, so the conclusion `Inv []` records that every element was handled. The body must
`yield`; a loop that can `break` is out of scope (none of the kernel's loops do). -/
theorem M.WF.forIn {c : VContext} {f : α → β → M (ForInStep β)}
    {Inv : List α → β → VState → Prop}
    (H : ∀ v vs b s, Inv (v :: vs) b s →
      (f v b).WF c s fun r s' => ∃ b', r = .yield b' ∧ Inv vs b' s') :
    ∀ {vs : List α} {b : β} {s : VState}, Inv vs b s →
      (forIn vs b f).WF c s fun b' s' => Inv [] b' s'
  | [], _, _, h => .pure h
  | v :: vs, b, s, h => by
    rw [List.forIn_cons]
    refine (H v vs b s h).bind fun r s' _ hr => ?_
    obtain ⟨b', rfl, hinv⟩ := hr
    exact M.WF.forIn H hinv

theorem M.WF.bindThrow {c : VContext} {s : VState} {x : M α} {f : α → M β} {Q}
    (h : x.WF c s fun _ _ => False) : (x >>= f).WF c s Q :=
  h.bind fun _ _ _ hf => hf.elim

/-- Loop rule for `addMutual`'s header loop, whose accumulator is the set of names seen so
far: each iteration rejects a name already in the set, so the whole block is duplicate-free. -/
theorem M.WF.forInFresh {c : VContext} {Q : Lean.DefinitionVal → β → Prop}
    {f : Lean.DefinitionVal → NameSet → M (ForInStep NameSet)}
    (H : ∀ v found s, (f v found).WF c s fun r _ =>
      found.contains v.name = false ∧ (∃ b, Q v b) ∧ r = .yield (found.insert v.name)) :
    ∀ {vs : List Lean.DefinitionVal} {found : NameSet} {s : VState},
      (ForIn.forIn vs found f).WF c s fun _ _ =>
        (∃ bs, List.Forall₂ Q vs bs) ∧ (vs.map (·.name)).Nodup ∧
          ∀ v ∈ vs, found.contains v.name = false
  | [], _, _ => .pure ⟨⟨[], .nil⟩, by simp, by simp⟩
  | v :: vs, found, s => by
    rw [List.forIn_cons]
    refine (H v found s).bind fun r s' _ h => ?_
    obtain ⟨hfresh, ⟨b, hb⟩, rfl⟩ := h
    refine (M.WF.forInFresh H (vs := vs) (found := found.insert v.name)).mono
      fun _ _ _ h => ?_
    obtain ⟨⟨bs, hbs⟩, hnd, hmem⟩ := h
    refine ⟨⟨b :: bs, .cons hb hbs⟩, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      obtain ⟨w, hw, hwn⟩ := List.mem_map.1 hm
      have := hmem w hw
      rw [NameSet.contains_insert, hwn] at this
      simp at this
    · intro w hw
      cases hw with
      | head => exact hfresh
      | tail _ hw =>
        have := hmem w hw
        rw [NameSet.contains_insert] at this
        exact (by simpa using this : _ ∧ _).2

/-- Loop rule for a loop whose elements are already related to a list `cis`, so each iteration
may use the datum paired with the element it processes; each refines its `ci` to a `ci'`
related by `R`. -/
theorem M.WF.forInForall₂ {c : VContext} {f : α → Unit → M (ForInStep Unit)}
    {P : α → β → Prop} {R : β → β → Prop} {Q : α → β → Prop}
    (H : ∀ v ci s, P v ci → (f v ()).WF c s fun r _ =>
      (∃ ci', R ci ci' ∧ Q v ci') ∧ r = .yield ()) :
    ∀ {vs : List α} {cis : List β} {s : VState}, List.Forall₂ P vs cis →
      (ForIn.forIn vs () f).WF c s fun _ _ =>
        ∃ cis', List.Forall₂ R cis cis' ∧ List.Forall₂ Q vs cis' := by
  intro vs cis s h
  induction h generalizing s with
  | nil => exact .pure ⟨[], .nil, .nil⟩
  | @cons v ci vs cis hd tl ih =>
    rw [List.forIn_cons]
    refine (H v ci s hd).bind fun r s' _ h => ?_
    obtain ⟨⟨ci', hR, hQ⟩, rfl⟩ := h
    refine (ih (s := s')).mono fun _ _ _ h => ?_
    obtain ⟨cis', h1, h2⟩ := h
    exact ⟨ci' :: cis', .cons hR h1, .cons hQ h2⟩

/-- The `FVarsBelow` is kept, not dropped: a caller that reduced a term living in some sub-context
needs to know the result still does, and reduction is the only step where that could fail. -/
nonrec theorem whnf.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (whnf e) fun e₁ _ => c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' := (whnf.WF he).run

nonrec theorem whnfCore.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (whnfCore e) fun e₁ _ => c.FVarsBelow e e₁ ∧ c.TrExpr e₁ e' :=
  (whnfCore.WF he).run

/-- The `M`-level wrapper falls back to `e` itself when there is nothing to unfold, so unlike the
`RecM` form it always returns something definitionally equal to its input. -/
nonrec theorem unfoldDefinition.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (unfoldDefinition e) fun e₁ _ => c.TrExpr e₁ e' := by
  refine (unfoldDefinition.WF he).run.bind fun oe _ _ H => ?_
  cases oe with
  | some => exact .pure H.2
  | none => exact .pure (he.trExpr c.Ewf c.Δwf)

/-- In `inferOnly` mode the caller has to supply the translation, since that mode assumes the
term is already known to be well typed. -/
nonrec theorem inferType.WF' [VEnv.Injective] {c : VContext} {s : VState}
    (h1 : e.FVarsIn (· ∈ c.vlctx.fvars))
    (hinf : inferOnly = true → ∃ e', c.TrExprS e e') :
    M.WF c s (inferType e inferOnly) fun ty _ => ∃ e' ty', c.TrTyping e ty e' ty' :=
  (inferType.WF' h1 hinf).run

nonrec theorem inferType.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (inferType e inferOnly) fun ty _ => ∃ ty', c.TrTyping e ty e' ty' :=
  (inferType.WF he).run

/-- `checkType` is `inferType` at `inferOnly := false`, where the obligation is vacuous. -/
theorem checkType.WF [VEnv.Injective] {c : VContext} {s : VState} (h1 : e.FVarsIn (· ∈ c.vlctx.fvars)) :
    M.WF c s (checkType e) fun ty _ => ∃ e' ty', c.TrTyping e ty e' ty' := inferType.WF' h1 nofun

/-- `checkType` on a constant applied within its declared type's literal binders: each argument
has the type of its binder, instantiated by the earlier arguments (`LitApp`). -/
theorem checkType.WF_lit [VEnv.Injective] {c : VContext} {s : VState} (h1 : e.FVarsIn (· ∈ c.vlctx.fvars)) :
    M.WF c s (checkType e) fun ty _s' => (∃ e' ty', c.TrTyping e ty e' ty') ∧
      LitApp c.env (ArgTyped c.venv c.lparams c.vlctx) e ty := by
  show M.WF c s (readThe Context >>= fun ctx =>
    Inner.inferType e false (Methods.withFuel ctx.fuel.recDepth)) _
  refine (?_ : M.WF c s (Inner.inferType e false (Methods.withFuel c.toContext.fuel.recDepth)) _)
  generalize c.toContext.fuel.recDepth = n
  cases n with
  | zero => exact .throw
  | succ n =>
    exact ((inferType'.WF_lit (inferOnly := false) h1 nofun) _ Methods.withFuel.WF).le
      fun _ _ _ h => ⟨h.1, h.2 rfl⟩

/-- What `LitApp` says in the type theory: a constant whose declared type translates to the
telescope `L` over `R`, applied to arguments `Ds` for the binders of `L`, has each argument typed
at its binder, at the levels and the earlier arguments. -/
theorem LitApp.argTypes [VEnv.Injective] {c : VContext} {s : VState} (_wf : s.WF c) {J : Name} {ls : List Level}
    {Ds : Array Expr} {ty : Expr} {ci : ConstantInfo} {ls' : List VLevel} {L : List VExpr}
    {R : VExpr} {Ds' : List VExpr}
    (H : LitApp c.env (ArgTyped c.venv c.lparams c.vlctx)
      (mkAppN (.const J ls) Ds) ty)
    (hfind : c.env.find? J = some ci)
    (hty : TrExprS c.venv ci.levelParams [] ci.type (.foralls L R))
    (hls : ls.mapM (VLevel.ofLevel c.lparams) = some ls')
    (hlen : ci.levelParams.length = ls.length) (hL : L.length = Ds.size)
    (hsz : Ds.size ≤ ci.type.leadingForalls)
    (hfv : ∀ a ∈ Ds.toList, FVarsIn (· ∈ c.vlctx.fvars) a)
    (hDs : List.Forall₂ c.TrExprS Ds.toList Ds') :
    ∀ k (a : VExpr) (A : VExpr), Ds'[k]? = some a → L[k]? = some A →
      c.HasType a ((A.instL ls').subst (VExpr.Subst.dflt.consList (Ds'.take k))) := by
  have hΓ := c.Δwf.toCtx
  have hDl : Ds'.length = Ds.size := by
    rw [← Lean4Lean.List.Forall₂.length_eq hDs, Array.length_toList]
  have hlsW : ∀ l ∈ ls', l.WF c.lparams.length := .of_mapM_ofLevel hls
  obtain ⟨-, hargs⟩ := H BEq.rfl hfind hsz
  generalize hT : ci.instantiateTypeLevelParams ls = T at hargs
  have hT' : T = ci.type.instantiateLevelParams ci.levelParams ls := by
    rw [← hT]; rfl
  obtain ⟨X₀, hX₀, -⟩ := hty.instL c.Ewf (Δ := []) trivial hls hlen
  have hX₀e := TrExprS.instL_eqUpTo hls hlen hty hX₀ .nil
  have hX₀c : c.TrExprS T X₀ := by
    have := hX₀.weakFV c.Ewf.ordered (.from_nil c.mlctx.noBV) c.Δwf
    rw [hT']
    rwa [(hX₀.wf c.Ewf.ordered (by exact trivial)).closedN c.Ewf.ordered trivial |>.liftN_eq
      (Nat.zero_le _)] at this
  have hcl : ((VExpr.foralls L R).instL ls').ClosedN :=
    ((hty.wf c.Ewf.ordered (by exact trivial)).closedN c.Ewf.ordered trivial).instL
  have htrans {v' Tref A : VExpr} (hT : c.HasType v' Tref)
      (hE : VEnv.EqUpToLevels c.lparams.length Tref A) : c.HasType v' A :=
    let ⟨_, hS⟩ := hT.isType c.Ewf.ordered hΓ
    hT.defeqU_r c.Ewf hΓ ⟨_, VEnv.IsDefEq.eqUpToLevels c.Ewf.ordered hΓ hS hE⟩
  -- the kernel's walk down the declared type, with the arguments typed so far
  have walk : ∀ i ≤ Ds.size,
      Inner.ProjWalk c (L.map (·.instL ls')) (R.instL ls') Ds' i
        (T.instForall (Ds.toList.take i)) ∧
      ∀ k < i, ∀ (a A : VExpr), Ds'[k]? = some a → L[k]? = some A →
        c.HasType a ((A.instL ls').subst (VExpr.Subst.dflt.consList (Ds'.take k))) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⟨⟨X₀, by simpa [Expr.instForall] using hX₀c, ?_⟩, ?_⟩, by simp⟩
      · simp only [List.drop_zero, List.take_zero, VExpr.Subst.consList_nil]
        rw [← VExpr.instL_foralls, hcl.subst_eq nofun]
        exact hX₀e
      · simp only [List.length_map, List.take_zero, Expr.instForall, Nat.sub_zero, hT',
          Expr.leadingForalls_instantiateLevelParams, hL]
        exact hsz
    | succ i ih =>
      intro hi
      obtain ⟨W, hprev⟩ := ih (Nat.le_of_succ_le hi)
      have hiL : i < (L.map (·.instL ls')).length := by simp [hL]; omega
      obtain ⟨nm, dom, b, bi, A, B, hr, hdom, hb, -, hAe, hBe, har⟩ := W.step hiL
      have hiD : i < Ds.size := by omega
      obtain ⟨a, ha, hx⟩ := List.Forall₂.getElem?_l hDs
        (show Ds.toList[i]? = some Ds[i] by simp [hiD])
      have Hc := hargs i hiD
      rw [hr] at Hc
      obtain ⟨x', A', hx', hA', hxA⟩ := Hc (hfv _ (by simp)) hdom.fvarsIn
      cases hx'.unique (TrExprS.IsUnique.all _) hx
      cases hA'.unique (TrExprS.IsUnique.all _) hdom
      have hAi : (L.map (·.instL ls'))[i] = L[i].instL ls' := by simp
      refine ⟨?_, fun k hk a' A₀ ha' hA₀ => ?_⟩
      · have := Inner.ProjWalk.inst hb hBe har hx hxA ha
        rwa [List.take_add_one, show Ds.toList[i]? = some Ds[i] by simp [hiD], Option.toList_some,
          Expr.instForall_concat, hr]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hprev k hk a' A₀ ha' hA₀
      · cases ha.symm.trans ha'
        have hLk : L[k] = A₀ := by
          rw [List.getElem?_eq_some_iff] at hA₀; exact hA₀.2
        rw [hAi, hLk] at hAe
        exact htrans hxA hAe.symm
  intro k a A ha hA
  have hk : k < Ds.size := hDl ▸ (List.getElem?_eq_some_iff.1 ha).1
  exact (walk Ds.size (Nat.le_refl _)).2 k hk a A ha hA

theorem LitApp.mono {c : VContext} {s s' : VState} (_le : s ≤ s')
    (H : LitApp c.env (ArgTyped c.venv c.lparams c.vlctx) e ty) :
    LitApp c.env (ArgTyped c.venv c.lparams c.vlctx) e ty :=
  H

/-- Checking each of a list of terms, as `addInductive` checks its nested occurrences: each
translates, and is a `LitApp` at the end. -/
theorem checkType.forM_lit [VEnv.Injective] {c : VContext} {s : VState} (xs : List α) (f : α → Expr)
    (hfv : ∀ x ∈ xs, (f x).FVarsIn (· ∈ c.vlctx.fvars)) :
    M.WF c s (xs.forM fun x => do _ ← checkType (f x)) fun _ _s' => ∀ x ∈ xs,
      (∃ e', c.TrExprS (f x) e') ∧ ∃ ty,
        LitApp c.env (ArgTyped c.venv c.lparams c.vlctx) (f x) ty := by
  induction xs generalizing s with
  | nil => exact .pure nofun
  | cons x xs ih =>
    show M.WF c s ((do _ ← checkType (f x)) >>= fun _ => xs.forM fun x => do _ ← checkType (f x)) _
    simp only [bind_assoc, pure_bind]
    refine (checkType.WF_lit (hfv x (.head _))).bind fun ty s₁ _ ⟨⟨_, _, _, he, _⟩, H⟩ => ?_
    refine (ih fun y hy => hfv y (.tail _ hy)).le fun _ s₂ le h y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨⟨_, he⟩, ty, H.mono le⟩
    · exact h y hy

nonrec theorem isDefEq.WF [VEnv.Injective] {c : VContext} {s : VState}
    (he₁ : c.TrExprS e₁ e₁') (he₂ : c.TrExprS e₂ e₂') :
    M.WF c s (isDefEq e₁ e₂) fun b _ => b → c.IsDefEqU e₁' e₂' :=
  (isDefEq.WF he₁ he₂).run

nonrec theorem isProp.WF [VEnv.Injective] {c : VContext} {s : VState}
    (he : c.TrExprS e e') : (isProp e).WF c s fun b _ => b → c.HasType e' (.sort .zero) :=
  (isProp.WF he).run

theorem ensureSort.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (ensureSort e e₀) fun e1 _ => c.TrExpr e1 e' ∧ ∃ u, e1 = .sort u :=
  (ensureSortCore.WF he).run.mono fun _ _ _ h => ⟨h.2.1, h.1⟩

theorem ensureForall.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (ensureForall e) fun e1 _ =>
      c.TrExpr e1 e' ∧ ∃ name ty body bi, e1 = .forallE name ty body bi :=
  (ensureForallCore.WF he).run.mono fun _ _ _ h => h.2

/-- At `inferOnly := false` the translation is an *output* rather than an input, so this is how a
caller learns that a term it has not otherwise translated is a type -- which is what the primitive
checker's `ensureType` calls are for. -/
theorem ensureType.WF' [VEnv.Injective] {c : VContext} {s : VState}
    (h1 : e.FVarsIn (· ∈ c.vlctx.fvars))
    (hinf : inferOnly = true → ∃ e', c.TrExprS e e') :
    M.WF c s (ensureType e inferOnly) fun e1 _ => ∃ e', c.TrExprS e e' ∧ ∃ u u', e1 = .sort u ∧
      VLevel.ofLevel c.lparams u = some u' ∧ c.HasType e' (.sort u') := by
  refine (inferType.WF' h1 hinf).bind fun _ _ _ ⟨_, _, _, a1, a2, a3⟩ => ?_
  refine (ensureSort.WF a2).mono fun _ _ _ ⟨⟨_, b1, b2⟩, b3⟩ => ?_
  obtain ⟨_, rfl⟩ := b3; let .sort b1 := b1
  exact ⟨_, a1, _, _, rfl, b1, a3.defeqU_r c.Ewf c.Δwf b2.symm⟩

theorem ensureType.WF [VEnv.Injective] {c : VContext} {s : VState} (he : c.TrExprS e e') :
    M.WF c s (ensureType e inferOnly) fun e1 _ => ∃ e', c.TrExprS e e' ∧ ∃ u u', e1 = .sort u ∧
      VLevel.ofLevel c.lparams u = some u' ∧ c.HasType e' (.sort u') :=
  ensureType.WF' he.fvarsIn fun _ => ⟨_, he⟩
