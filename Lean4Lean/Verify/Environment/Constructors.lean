import Lean4Lean.Verify.Environment.Syntactic
import Lean4Lean.Verify.Typing.Zeta

/-!
# Verifying `checkConstructors`

Each constructor's type is walked as the kernel walks it: parameters checked against the block's,
then each field checked to be a type of a small enough sort, positive in a safe block, and finally
the type's result checked to be the block's type at the parameters.
-/

namespace Lean4Lean
open Lean hiding Environment Exception
open Kernel

theorem VExpr.mentions_liftN {ns : List Name} {n : Nat} :
    ∀ (e : VExpr) (k : Nat), (e.liftN n k).mentions ns = e.mentions ns
  | .bvar _, _ | .sort _, _ | .const .., _ => rfl
  | .app f a, k => by simp [VExpr.liftN, VExpr.mentions, mentions_liftN f, mentions_liftN a]
  | .lam A b, k | .forallE A b, k => by
    simp [VExpr.liftN, VExpr.mentions, mentions_liftN A, mentions_liftN b]
  | .proj _ _ e, k => by simp [VExpr.liftN, VExpr.mentions, mentions_liftN e]

theorem VLCtx.find?_not_mentions {ns : List Name} : ∀ {Δ : VLCtx} {v e A},
    (∀ x ∈ Δ, x.2.value.mentions ns = false) → Δ.find? v = some (e, A) → e.mentions ns = false
  | [], _, _, _, _, h => by cases h
  | (ofv, d) :: Δ, v, e, A, H, h => by
    simp only [VLCtx.find?] at h
    split at h
    · cases h; exact H _ (.head _)
    · obtain ⟨⟨e₁, A₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      cases h2
      rw [VExpr.mentions_liftN]
      exact find?_not_mentions (fun x hx => H x (.tail _ hx)) h1

theorem _root_.Lean.Literal.toConstructor_anySub {p : Expr → Bool} (l : Literal)
    (hp : ∀ e, p e = true → ∃ c us, e = .const c us ∧ c ∉ [``Nat.zero, ``Nat.succ] ∧
      (l.typeName = ``String → c ∉ [``String.ofList, ``Char.ofNat, ``Char, ``List.nil, ``List.cons])) :
    l.toConstructor.anySub p = false := by
  have hl : ∀ l, p (.lit l) = false := by
    intro l; cases h : p (.lit l); · rfl
    obtain ⟨_, _, ⟨⟩, _⟩ := hp _ h
  have happ : ∀ f a, p (.app f a) = false := by
    intro f a; cases h : p (.app f a); · rfl
    obtain ⟨_, _, ⟨⟩, _⟩ := hp _ h
  have hc (c us) (h : c ∈ [``Nat.zero, ``Nat.succ] ∨ l.typeName = ``String ∧
      c ∈ [``String.ofList, ``Char.ofNat, ``Char, ``List.nil, ``List.cons]) :
      p (.const c us) = false := by
    cases e : p (.const c us); · rfl
    obtain ⟨_, _, ⟨⟩, h1, h2⟩ := hp _ e
    rcases h with h | ⟨h3, h⟩; exacts [absurd h h1, absurd h (h2 h3)]
  cases l with
  | natVal n =>
    cases n <;> simp [Literal.toConstructor, Expr.natLitToConstructor, Expr.natZero, Expr.natSucc,
      Expr.anySub, hc, hl, happ]
  | strVal s =>
    have h1 := hc ``String.ofList [] (.inr ⟨rfl, by simp⟩)
    have h2 := hc ``Char.ofNat [] (.inr ⟨rfl, by simp⟩)
    have h3 := hc ``Char [] (.inr ⟨rfl, by simp⟩)
    have h4 := hc ``List.nil [.zero] (.inr ⟨rfl, by simp⟩)
    have h5 := hc ``List.cons [.zero] (.inr ⟨rfl, by simp⟩)
    simp only [Literal.toConstructor, Expr.strLitToConstructor, Expr.anySub, happ, h1,
      Bool.false_or]
    induction s.toList with
    | nil => simp [Expr.anySub, happ, h3, h4]
    | cons a as ih => simp [Expr.anySub, happ, hl, h2, h3, h5, ih]

/-- A translation mentions a constant only if the expression does, or through a literal or a
projection's type, which is a type a block was recorded for. For the names a block adds, neither
brings them in. -/
theorem TrExprS.not_mentions {venv : VEnv} {Us : List Name} {p : Expr → Bool}
    {ns : List Name} (henv : venv.WF)
    (hns : ∀ c us, p (.const c us) = false → c ∉ ns)
    (hlit : ∀ l, venv.ContainsLits l → l.toConstructor.anySub p = false)
    (hind : ∀ n b, venv.inducts n = some b → n ∉ ns)
    {Δ e e'} (H : TrExprS venv Us Δ e e') (hΔ : Δ.WF venv Us.length)
    (hΔv : ∀ x ∈ Δ, x.2.value.mentions ns = false)
    (he : e.anySub p = false) : e'.mentions ns = false := by
  induction H with
  | bvar h1 | fvar h1 => exact VLCtx.find?_not_mentions hΔv h1
  | sort => rfl
  | const =>
    rename_i c _ _ us _ _ _
    simp only [VExpr.mentions, List.contains_eq_mem, decide_eq_false_iff_not]
    exact hns _ us (by simpa [Expr.anySub] using he)
  | app _ _ _ _ ih1 ih2 =>
    simp only [Expr.anySub, Bool.or_eq_false_iff] at he
    simp [VExpr.mentions, ih1 hΔ hΔv he.1.2, ih2 hΔ hΔv he.2]
  | lam h1 _ _ ih1 ih2 | forallE h1 _ _ _ ih1 ih2 =>
    simp only [Expr.anySub, Bool.or_eq_false_iff] at he
    have hΔ' : VLCtx.WF venv Us.length ((none, .vlam _) :: _) := ⟨hΔ, nofun, h1⟩
    simp [VExpr.mentions, ih1 hΔ hΔv he.1.2, ih2 hΔ' (by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact hΔv x hx) he.2]
  | letE h1 _ _ _ _ ih2 ih3 =>
    simp only [Expr.anySub, Bool.or_eq_false_iff] at he
    have hv := ih2 hΔ hΔv he.1.2
    refine ih3 ⟨hΔ, nofun, h1⟩ (fun x hx => ?_) he.2
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact hΔv x hx
  | lit h1 _ ih => exact ih hΔ hΔv (hlit _ h1)
  | mdata _ ih =>
    simp only [Expr.anySub, Bool.or_eq_false_iff] at he
    exact ih hΔ hΔv he.2
  | proj h1 h2 ih =>
    simp only [Expr.anySub, Bool.or_eq_false_iff] at he
    obtain ⟨_, _, _, _, _, _, _, _, hs, -⟩ := h2.proj_inv henv.ordered hΔ.toCtx
    simp [VExpr.mentions, ih hΔ hΔv he.2, hind _ _ hs]

/-- The constants literals translate through come from before a block of fresh, non-primitive
names: the primitive ones by name, and `Char`, `List.nil` and `List.cons` because `String.ofList`'s
specification types them. -/
theorem Literal.toConstructor_anySub_of_fresh {venv₀ venv : VEnv} {ns : List Name}
    (henv₀ : venv₀.WF) (hprim₀ : venv₀.HasPrimitives)
    (hfresh : ∀ n ∈ ns, venv₀.constants n = none)
    (hnew : ∀ n, venv.constants n ≠ none → venv₀.constants n = none → n ∈ ns)
    (hnp : ∀ n ∈ ns, Environment.primitives.contains n = false)
    {p : Expr → Bool} (hp : ∀ e, p e = true → ∃ c us, e = .const c us ∧ c ∈ ns)
    (l : Literal) (hl : venv.ContainsLits l) : l.toConstructor.anySub p = false := by
  have hprimc {n} (h : n ∈ ns) (s) (hs : (n, s) ∈ primSpecs) : False := by
    have := mem_primSpecs_contains hs; simp [hnp n h] at this
  have hold {n} (hs : ∃ s, (n, s) ∈ primSpecs) (h : venv.contains n) : venv₀.contains n := by
    obtain ⟨s, hs⟩ := hs
    obtain ⟨ci, hci⟩ := h
    cases h0 : venv₀.constants n with
    | some ci => exact ⟨ci, h0⟩
    | none => exact (hprimc (hnew n (by simp [hci]) h0) s hs).elim
  refine l.toConstructor_anySub fun e he => ?_
  obtain ⟨c, us, rfl, hc⟩ := hp e he
  refine ⟨c, us, rfl, ?_, fun hstr => ?_⟩
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hprimc hc (.typeEq .nat) (by simp [primSpecs])
    · exact hprimc hc (.typeEq (.forallE .nat .nat)) (by simp [primSpecs])
  · cases l with
    | natVal => simp [Literal.typeName] at hstr
    | strVal s =>
    obtain ⟨-, hso⟩ := hl
    have ⟨ci, hci⟩ := hold ⟨.stringOfList, by simp [primSpecs]⟩ hso
    obtain ⟨-, hnil, hcons⟩ := hprim₀ (``String.ofList, .stringOfList) (by simp [primSpecs]) ci hci
    have hΓ : OnCtx ([] : List VExpr) (venv₀.IsType 0) := trivial
    obtain ⟨_, _, hnil1, hnil2⟩ := hnil.app_inv henv₀.ordered hΓ
    obtain ⟨_, _, hcons1, -⟩ := hcons.app_inv henv₀.ordered hΓ
    obtain ⟨_, h1, -⟩ := hnil1.const_inv henv₀.ordered hΓ
    obtain ⟨_, h2, -⟩ := hnil2.const_inv henv₀.ordered hΓ
    obtain ⟨_, h3, -⟩ := hcons1.const_inv henv₀.ordered hΓ
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have h0 := hfresh c hc
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact hprimc hc .stringOfList (by simp [primSpecs])
    · exact hprimc hc (.typeEq (.forallE .nat .char)) (by simp [primSpecs])
    · simp [h2] at h0
    · simp [h1] at h0
    · simp [h3] at h0

theorem List.forIn_early_none {β : Type} (bad : Nat → Bool) (r : β) : ∀ (l : List Nat),
    (forIn (m := Id) l ((none : Option β), ()) fun i _ =>
      if bad i = true then pure (ForInStep.done (some r, ())) else pure (.yield (none, ()))).1 = none →
    ∀ i ∈ l, bad i = false
  | [], _ => nofun
  | a :: l, h => by
    simp only [List.forIn_cons] at h
    cases hb : bad a
    · simp only [hb, Bool.false_eq_true, if_false] at h
      intro i hi; rcases List.mem_cons.1 hi with rfl | hi
      · exact hb
      · exact List.forIn_early_none bad r l h i hi
    · simp [hb] at h

theorem Std.Range.forIn_early_none {β : Type} (bad : Nat → Bool) (r : β) (a b : Nat)
    (h : (forIn (m := Id) [a:b] ((none : Option β), ()) fun i _ =>
      if bad i = true then pure (ForInStep.done (some r, ())) else pure (.yield (none, ()))).1 = none) :
    ∀ i, a ≤ i → i < b → bad i = false := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  intro i h1 h2
  refine List.forIn_early_none bad r _ h i ?_
  simp [List.mem_range'_1, Std.Legacy.Range.size]; omega

theorem List.forIn_find_some (good : Nat → Bool) : ∀ (l : List Nat),
    ∃ r, (forIn (m := Option) l ((none : Option Nat), ()) fun i _ =>
      if good i = true then pure (ForInStep.done (some i, ())) else pure (.yield (none, ()))) =
      some (r, ()) ∧ ∀ j, r = some j → j ∈ l ∧ good j = true
  | [] => ⟨none, rfl, nofun⟩
  | a :: l => by
    simp only [List.forIn_cons]
    cases hb : good a
    · simp only [Bool.false_eq_true, if_false]
      obtain ⟨r, h1, h2⟩ := List.forIn_find_some good l
      exact ⟨r, by simpa using h1, fun j hj => let h := h2 j hj; ⟨.tail _ h.1, h.2⟩⟩
    · simp only [if_true]
      exact ⟨some a, rfl, fun j hj => by cases hj; exact ⟨.head _, hb⟩⟩

theorem List.forIn_early (bad : Nat → Bool) : ∀ (l : List Nat),
    (forIn (m := Id) l ((none : Option Bool), ()) fun i _ =>
      if bad i = true then pure (ForInStep.done (some false, ())) else pure (.yield (none, ()))) =
      if l.any bad then (some false, ()) else (none, ())
  | [] => rfl
  | a :: l => by
    simp only [List.forIn_cons, List.any_cons]
    by_cases h : bad a = true
    · simp [h]; rfl
    · simp only [h, if_false, Bool.false_eq_true, Bool.false_or]
      exact List.forIn_early bad l

theorem VLCtx.find?_fvar_index : ∀ {Δ : VLCtx}, Δ.FVWF →
    (∀ x ∈ Δ, x.1.isSome ∧ ∃ A, x.2 = .vlam A) →
    ∀ {p fv}, Δ.fvars[p]? = some fv → ∃ A, Δ.find? (.inr fv) = some (.bvar p, A)
  | [], _, _, _, _, h => by simp at h
  | (none, _) :: _, _, H, _, _, _ => by simpa using (H _ (.head _)).1
  | (some (fv', deps), d) :: Δ, hfv, H, p, fv, h => by
    obtain ⟨-, A, rfl⟩ := H _ (.head _)
    cases p with
    | zero =>
      simp at h; subst h
      exact ⟨_, by simp [VLCtx.find?, VLCtx.next, VLocalDecl.value]; rfl⟩
    | succ p =>
      simp at h
      have hne : fv' ≠ fv := fun e => by
        subst e; exact (hfv.2 _ _ rfl).1 (List.mem_of_getElem? h)
      obtain ⟨A', hA'⟩ := find?_fvar_index hfv.1 (fun x hx => H x (.tail _ hx)) h
      refine ⟨A'.liftN 1, ?_⟩
      simp [VLCtx.find?, VLCtx.next, hne, hA', VLocalDecl.depth, VExpr.liftN]

theorem List.idxOf_getElem_of_nodup {α} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup)
    {j : Nat} (hj : j < l.length) : l.idxOf l[j] = j := by
  have hlt : l.idxOf l[j] < l.length := List.idxOf_lt_length_iff.2 (List.getElem_mem hj)
  exact (List.getElem_inj (h₀ := hlt) (h₁ := hj) h).1 (List.getElem_idxOf hlt)

theorem VLevel.mapM_ofLevel_params {Us : List Name} (h : Us.Nodup) :
    (Us.map Level.param).mapM (VLevel.ofLevel Us) = some (VLevel.params Us.length) := by
  rw [List.mapM_eq_some]
  refine List.forall₂_of_getElem? (by simp) fun j a b h1 h2 => ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff, VLevel.params] at h1 h2
  obtain ⟨n, hn, rfl⟩ := h1
  obtain ⟨j', hj', rfl⟩ := h2
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 hn
  simp [List.getElem?_range hjl] at hj'; subst hj'
  simp [VLevel.ofLevel, List.idxOf_getElem_of_nodup h hjl, hjl]

/-- `e` is a pi telescope of `n` binders ending in a sort. -/
def VExpr.EndsInSort : Nat → VExpr → Prop
  | 0, .sort _ => True
  | n + 1, .forallE _ B => EndsInSort n B
  | _, _ => False

theorem VExpr.EndsInSort.inst : ∀ {n : Nat} {e : VExpr} (a : VExpr) (k : Nat),
    e.EndsInSort n → (e.inst a k).EndsInSort n
  | 0, .sort _, _, _, _ => trivial
  | n + 1, .forallE _ B, a, k, h => EndsInSort.inst (n := n) (e := B) a (k + 1) h

theorem VExpr.EndsInSort.foralls {u : VLevel} : ∀ (As : List VExpr),
    (VExpr.foralls As (.sort u)).EndsInSort As.length
  | [] => trivial
  | _ :: As => EndsInSort.foralls (u := u) As

/-- An application of a term whose type ends in a sort after as many binders is a type. -/
theorem VEnv.IsType.appN_of_endsInSort [VEnv.Injective] {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.WF)
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as : List VExpr) {f F G : VExpr},
    env.HasType U Γ f F → env.IsDefEqU U Γ F G → G.EndsInSort as.length →
    VExpr.WF env U Γ (f.appN as) → env.IsType U Γ (f.appN as)
  | [], _, _, .sort _, hf, hFG, _, _ => ⟨_, hf.defeqU_r henv hΓ hFG⟩
  | a :: as, f, F, .forallE A' B', hf, hFG, hG, hwf => by
    have ⟨_, hfa⟩ := VExpr.WF.appN_inv henv.ordered hΓ (vs := as) (e := .app f a) hwf
    obtain ⟨A, B, hfAB, ha⟩ := VEnv.HasType.app_inv henv.ordered hΓ hfa
    have h1 : env.IsDefEqU U Γ (.forallE A B) (.forallE A' B') :=
      ((hf.uniqU henv hΓ hfAB).symm).trans henv hΓ hFG
    obtain ⟨-, u, hBB'⟩ := h1.forallE_inv henv hΓ
    have h2 := hBB'.instDF henv.ordered hΓ ha
    exact IsType.appN_of_endsInSort henv hΓ as (f := .app f a) (.app hfAB ha) ⟨_, h2⟩
      (VExpr.EndsInSort.inst (n := as.length) (e := B') a 0 hG) hwf

namespace AddInductive
open TypeChecker

theorem isValidIndApp?_some {stats : InductiveStats} {t : Expr} {j : Nat}
    (h : isValidIndApp? stats t = some j) :
    j < stats.indConsts.size ∧ isValidIndAppIdx stats j t.getAppFn t.getAppArgs = true := by
  unfold isValidIndApp? at h
  simp only [Expr.withApp_eq, Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨r, hr, hgood⟩ := List.forIn_find_some (fun i => isValidIndAppIdx stats i t.getAppFn t.getAppArgs)
    (List.range' 0 [:stats.indConsts.size].size)
  rw [hr] at h
  cases r with
  | none => simp at h
  | some r =>
    simp at h; subst h
    have := hgood _ rfl
    simp [List.mem_range'_1, Std.Legacy.Range.size] at this
    exact ⟨this.1, this.2⟩

theorem isValidIndAppIdx_true {stats : InductiveStats} {t : Expr} {j : Nat}
    (h : isValidIndAppIdx stats j t.getAppFn t.getAppArgs = true) :
    t.getAppFn == stats.indConsts[j]! ∧
    t.getAppArgs.size = stats.params.size + stats.nindices[j]! ∧
    (∀ k < stats.params.size, (stats.params[k]! != t.getAppArgs[k]!) = false) ∧
    (∀ k, stats.params.size ≤ k → k < t.getAppArgs.size →
      hasIndOcc stats.indConsts t.getAppArgs[k]! = false) := by
  unfold isValidIndAppIdx at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨by simpa using hc.1, hc.2, ?_⟩
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_early] at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true, List.mem_range'_1,
      Std.Legacy.Range.size] at h1 h2
    exact ⟨fun k hk => h1 k (by omega), fun k hk1 hk2 => h2 k (by omega)⟩
  · cases h

theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.vlam_entries {m : TypeChecker.MLCtx} {fvs tys}
    (h : m.IsTele fvs tys) : ∀ x ∈ m.vlctx, x.1.isSome ∧ ∃ A, x.2 = .vlam A := by
  induction h with
  | nil => nofun
  | vlam _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, _, rfl⟩
    · exact ih x hx

theorem _root_.Lean4Lean.VLCtx.fvars_length_of_some {Δ : VLCtx} (h : ∀ x ∈ Δ, x.1.isSome) :
    Δ.fvars.length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons x Δ ih =>
    match x, h x (.head _) with
    | (some _, _), _ => simp [ih fun x hx => h x (.tail _ hx)]

theorem Expr.eqv'_const {a : Expr} {n ls} (h : a.eqv' (.const n ls) = true) : a = .const n ls := by
  cases a <;> simp [Expr.eqv'] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem Expr.eqv'_fvar {a : Expr} {fv} (h : (Expr.fvar fv).eqv' a = true) : a = .fvar fv := by
  cases a <;> simp [Expr.eqv'] at h
  subst h; rfl

/-- The parameters' variables `pfvs` sit below `k` other binders in a context. -/
def ParamsAt (Δ : VLCtx) (k : Nat) (pfvs : List FVarId) : Prop :=
  ∀ i (hi : i < pfvs.length), ∃ A, Δ.find? (.inr pfvs[i]) = some (.bvar (k + (pfvs.length - 1 - i)), A)

theorem ParamsAt.cons_vlam {Δ : VLCtx} {k : Nat} {pfvs : List FVarId} {o : Option (FVarId × List FVarId)}
    {A : VExpr} (h : ParamsAt Δ k pfvs)
    (hfr : ∀ fv deps, o = some (fv, deps) → fv ∉ pfvs) :
    ParamsAt ((o, .vlam A) :: Δ) (k + 1) pfvs := by
  intro i hi
  obtain ⟨B, hB⟩ := h i hi
  refine ⟨B.liftN 1, ?_⟩
  cases o with
  | none =>
    simp [VLCtx.find?, VLCtx.next, hB, VLocalDecl.depth, VExpr.liftN, liftVar]; omega
  | some p =>
    have hne : p.1 ≠ pfvs[i] := fun e => hfr p.1 p.2 rfl (e ▸ List.getElem_mem hi)
    simp [VLCtx.find?, VLCtx.next, hne, hB, VLocalDecl.depth, VExpr.liftN, liftVar]; omega

theorem ParamsAt.tele_vlam {Δtop : VLCtx} {m : MLCtx} {pfvs params}
    (hm : m.IsTele pfvs params) (hfvwf : (Δtop ++ m.vlctx).FVWF)
    (htop : ∀ x ∈ Δtop, ∃ A, x.2 = .vlam A) :
    ParamsAt (Δtop ++ m.vlctx) Δtop.length pfvs := by
  induction Δtop with
  | nil =>
    intro i hi
    have hpos : m.vlctx.fvars[pfvs.length - 1 - i]? = some pfvs[i] := by
      rw [hm.fvars, List.getElem?_reverse (by omega), show pfvs.length - 1 - (pfvs.length - 1 - i) = i by omega]
      exact List.getElem?_eq_getElem hi
    simpa using VLCtx.find?_fvar_index hfvwf hm.vlam_entries hpos
  | cons x Δtop ih =>
    obtain ⟨A, hA⟩ := htop x (.head _)
    obtain ⟨o, d⟩ := x
    dsimp only at hA; subst hA
    have ih' := ih hfvwf.1 fun y hy => htop y (.tail _ hy)
    have hfr : ∀ fv deps, o = some (fv, deps) → fv ∉ pfvs := by
      rintro fv deps rfl hmem
      have h1 := (hfvwf.2 fv deps rfl).1
      apply h1
      simp only [VLCtx.fvars, List.append_eq, List.filterMap_append, List.mem_append]
      exact .inr (by rw [← VLCtx.fvars, hm.fvars, List.mem_reverse]; exact hmem)
    simpa [Nat.add_comm] using ih'.cons_vlam hfr

theorem ParamsAt.tele {Δtop : VLCtx} {m : MLCtx} {pfvs params}
    (hm : m.IsTele pfvs params) (hfvwf : (Δtop ++ m.vlctx).FVWF)
    (htop : ∀ x ∈ Δtop, x.1.isSome ∧ ∃ A, x.2 = .vlam A) :
    ParamsAt (Δtop ++ m.vlctx) Δtop.length pfvs :=
  ParamsAt.tele_vlam hm hfvwf fun x hx => (htop x hx).2

theorem ParamsAt.defeq {env : VEnv} {U : Nat} {Δ₁ Δ₂ : VLCtx} {k : Nat} {pfvs : List FVarId}
    (H : VLCtx.IsDefEq env U Δ₁ Δ₂) (hvl : ∀ x ∈ Δ₂, ∃ A, x.2 = .vlam A)
    (h : ParamsAt Δ₂ k pfvs) : ParamsAt Δ₁ k pfvs := by
  have hfind : ∀ {fv p B}, Δ₂.find? (.inr fv) = some (.bvar p, B) →
      ∃ B', Δ₁.find? (.inr fv) = some (.bvar p, B') := by
    clear h
    induction H with
    | nil => intro _ _ _ h; cases h
    | @cons o _ _ Δ₁ Δ₂ H _ hd ih =>
      obtain ⟨A₂, hA₂⟩ := hvl _ (.head _)
      cases hd with
      | vlet => cases hA₂
      | vlam =>
        intro fv p B hf
        cases o with
        | none =>
          simp only [VLCtx.find?, VLCtx.next] at hf ⊢
          obtain ⟨⟨e, B₀⟩, hf0, he⟩ := Option.bind_eq_some_iff.1 hf
          cases e with
          | bvar q =>
            simp only [VLocalDecl.depth, VExpr.liftN, liftVar, Nat.not_lt_zero, ite_false,
              Option.some.injEq, Prod.mk.injEq, VExpr.bvar.injEq] at he
            obtain ⟨rfl, -⟩ := he
            obtain ⟨B', hB'⟩ := ih (fun x hx => hvl x (.tail _ hx)) hf0
            exact ⟨B'.liftN 1, by simp [hB', VLocalDecl.depth, VExpr.liftN, liftVar]⟩
          | _ => simp [VLocalDecl.depth, VExpr.liftN] at he
        | some fp =>
          simp only [VLCtx.find?, VLCtx.next] at hf ⊢
          by_cases hfp : fp.1 = fv
          · subst hfp
            simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨h1, rfl⟩ := hf
            simp only [VLocalDecl.value, VExpr.bvar.injEq] at h1
            subst h1
            exact ⟨_, by simp only [beq_self_eq_true, ite_true, VLocalDecl.value]; rfl⟩
          · simp only [beq_iff_eq, hfp, ite_false] at hf ⊢
            obtain ⟨⟨e, B₀⟩, hf0, he⟩ := Option.bind_eq_some_iff.1 hf
            cases e with
            | bvar q =>
              simp only [VLocalDecl.depth, VExpr.liftN, liftVar, Nat.not_lt_zero, ite_false,
                Option.some.injEq, Prod.mk.injEq, VExpr.bvar.injEq] at he
              obtain ⟨rfl, -⟩ := he
              obtain ⟨B', hB'⟩ := ih (fun x hx => hvl x (.tail _ hx)) hf0
              exact ⟨B'.liftN 1, by simp [hB', VLocalDecl.depth, VExpr.liftN, liftVar]⟩
            | _ => simp [VLocalDecl.depth, VExpr.liftN] at he
  intro i hi
  obtain ⟨B, hB⟩ := h i hi
  exact hfind hB

/-- The expression `isValidIndAppIdx` accepts translates to the `j`th type at the parameters, the
variables `k` binders up, and at indices the block does not occur in. -/
theorem validIndApp_tr {venv : VEnv} {Us : List Name} (hUs : Us.Nodup)
    {stats : InductiveStats} {types : List InductiveType} {pfvs : List FVarId}
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = Us.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {Δ : VLCtx} {k : Nat} (hΔ : ParamsAt Δ k pfvs)
    {e : Expr} {E : VExpr} {j : Nat} (hval : isValidIndAppIdx stats j e.getAppFn e.getAppArgs = true)
    (hj : j < types.length) (hS : TrExprS venv Us Δ e E)
    {params' level isUnsafe d} (hd : Compat Us params' level isUnsafe types stats.nindices d)
    (hdp : d.params.length = pfvs.length)
    (hnm : ∀ a a', TrExprS venv Us Δ a a' →
      hasIndOcc stats.indConsts a = false → a'.mentions d.names = false) :
    ∃ T is, d.types[j]? = some T ∧ is.length = T.indices.length ∧
      E = .appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length k ++ is) ∧
      is.all (!·.mentions d.names) := by
  obtain ⟨hI, hsz, hpa, hocc⟩ := isValidIndAppIdx_true hval
  have hlenp : stats.params.size = pfvs.length := by
    rw [← Array.length_toList, hpar, List.length_map]
  have hjs : j < stats.indConsts.size := by rw [← Array.length_toList, hind]; simpa
  have hindj : stats.indConsts[j]! = .const types[j].name (Us.map .param) := by
    rw [getElem!_pos stats.indConsts j hjs, ← Array.getElem_toList]
    simp [hind, hlev]
  rw [hindj] at hI
  have hfn : e.getAppFn = .const types[j].name (Us.map .param) :=
    Expr.eqv'_const (by rw [← Expr.eqv_eq]; exact hI)
  have hargs : e.getAppArgs = e.getAppArgsList.toArray := Expr.getAppArgs_eq
  rw [← Expr.mkAppList_getAppArgsList e, hfn] at hS
  obtain ⟨F', as', rfl, hF, has⟩ := TrExprS.mkAppList_inv hS
  cases hF with | const _ hus _ => ?_
  rw [VLevel.mapM_ofLevel_params hUs] at hus; cases hus
  have hdn : d.types.map (·.name) = types.map (·.name) := hd.names
  have hjd : j < d.types.length := by have := congrArg List.length hdn; simp at this; omega
  have hTn : d.types[j].name = types[j].name := by
    have := congrArg (·[j]?) hdn; simpa [hjd, hj] using this
  have hnidx := hd.indices j d.types[j] (by simp [hjd])
  have hnij : stats.nindices[j]! = d.types[j].indices.length := by
    rw [getElem!_pos stats.nindices j (by
      have := Array.getElem?_eq_some_iff.1 hnidx; exact this.1)]
    have := Array.getElem?_eq_some_iff.1 hnidx; exact this.2
  have hlen' : as'.length = pfvs.length + d.types[j].indices.length := by
    rw [← (Lean4Lean.List.Forall₂.length_eq has), ← hnij, ← hlenp, ← hsz, hargs]; simp
  have hparam : ∀ i (hi : i < pfvs.length), as'[i]? = some (.bvar (pfvs.length - 1 - i + k)) := by
    intro i hi
    have hka : i < e.getAppArgsList.length := by
      rw [(Lean4Lean.List.Forall₂.length_eq has), hlen']; omega
    have hi' : i < pfvs.length := by omega
    have hpk : stats.params[i]! = .fvar (pfvs[i]'hi') := by
      rw [getElem!_pos stats.params i (by rw [hlenp]; exact hi), ← Array.getElem_toList]
      simp [hpar]
    have h1 := hpa i (by rw [hlenp]; exact hi)
    rw [hpk] at h1
    replace h1 : (Expr.fvar (pfvs[i]'hi') == e.getAppArgs[i]!) = true := by simpa [bne] using h1
    have h2 : e.getAppArgsList[i] = .fvar (pfvs[i]'hi') := by
      have := Expr.eqv'_fvar (by rw [← Expr.eqv_eq]; exact h1)
      rw [hargs] at this; simpa [List.getElem?_eq_getElem hka] using this
    obtain ⟨a', ha', htr⟩ := List.Forall₂.getElem?_l has (List.getElem?_eq_getElem hka)
    rw [ha']
    rw [h2] at htr
    cases htr with | fvar hf => ?_
    obtain ⟨_, hf'⟩ := hΔ i hi'
    rw [hf'] at hf; cases hf; simp [Nat.add_comm]
  refine ⟨d.types[j], as'.drop pfvs.length, by simp [hjd], by simp [hlen'], ?_, ?_⟩
  · rw [hTn, hd.uvars, hdp]
    conv => lhs; rw [← List.take_append_drop pfvs.length as']
    congr 2
    refine List.ext_getElem? fun m => ?_
    by_cases hm : m < pfvs.length
    · rw [List.getElem?_take, if_pos hm, hparam m hm]
      simp [VExpr.bvars, hm]
    · rw [List.getElem?_take, if_neg hm]
      simp [VExpr.bvars]; omega
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_drop]
    have hm' : pfvs.length + m < e.getAppArgsList.length := by
      rw [Lean4Lean.List.Forall₂.length_eq has]; simp at hm; omega
    obtain ⟨a', ha', htr⟩ := List.Forall₂.getElem?_l has (List.getElem?_eq_getElem hm')
    rw [List.getElem?_eq_getElem (by simp at hm; omega)] at ha'; cases ha'
    have := hocc (pfvs.length + m) (by omega) (by rw [hargs]; simpa using hm')
    rw [hargs] at this
    simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hm', Option.getD_some] at this
    simp [hnm _ _ htr this]


/-- What `hasIndOcc` looks for. -/
def indOccP (indConsts : Array Expr) : Expr → Bool
  | .const e _ => indConsts.any fun I => I.constName! == e
  | _ => false

theorem hasIndOcc_eq (indConsts : Array Expr) (e : Expr) :
    hasIndOcc indConsts e = e.anySub (indOccP indConsts) := by
  unfold hasIndOcc
  refine (anySubterm_eq (fun a b h => ?_) e).trans (congrArg (Expr.anySub · e) ?_)
  · cases a <;> cases b <;>
      simp only [(· == ·), Expr.eqv_eq, Expr.eqv', Bool.and_eq_true, reduceCtorEq] at h <;>
      try rfl
    all_goals
      rename_i n₁ _ n₂ _
      have : n₁ = n₂ := eq_of_beq (h.1 : (n₁ == n₂) = true)
      subst this; rfl
  · funext x; cases x <;> rfl

theorem indOccP_spec {stats : InductiveStats} {types : List InductiveType}
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels) :
    (∀ e, indOccP stats.indConsts e = true → ∃ c us, e = .const c us ∧ c ∈ types.map (·.name)) ∧
    (∀ c us, indOccP stats.indConsts (.const c us) = false → c ∉ types.map (·.name)) := by
  have key (c) : (stats.indConsts.any fun I => I.constName! == c) = true ↔
      c ∈ types.map (·.name) := by
    rw [← Array.any_toList, hind, List.any_map, List.any_eq_true]
    simp only [Function.comp, Expr.constName!, beq_iff_eq, List.mem_map]
  refine ⟨fun e h => ?_, fun c us h hm => ?_⟩
  · cases e with
    | const c us => exact ⟨c, us, rfl, (key c).1 h⟩
    | _ => cases h
  · rw [← key] at hm; simp [indOccP, hm] at h

/-- The freshness of a non-primitive block in the environment it is checked against. -/
structure BlockFresh (venv₀ venv : VEnv) (types : List InductiveType) : Prop where
  wf₀ : venv₀.WF
  prim₀ : venv₀.HasPrimitives
  wf : venv.WF
  fresh : ∀ t ∈ types, venv₀.constants t.name = none
  nonPrim : ∀ t ∈ types, Environment.primitives.contains t.name = false
  new : ∀ n, venv.constants n ≠ none → venv₀.constants n = none → n ∈ types.map (·.name)
  inducts : venv.inducts = venv₀.inducts

theorem BlockFresh.not_mentions {venv₀ venv : VEnv} {types : List InductiveType}
    (H : BlockFresh venv₀ venv types) {stats : InductiveStats}
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {Us : List Name} {Δ : VLCtx} (hΔ : Δ.WF venv Us.length)
    (hvl : ∀ x ∈ Δ, ∃ A, x.2 = .vlam A)
    {a a'} (ha : TrExprS venv Us Δ a a') (hocc : hasIndOcc stats.indConsts a = false) :
    a'.mentions (types.map (·.name)) = false := by
  have ⟨hp, hns⟩ := indOccP_spec hind
  have hfresh' : ∀ n ∈ types.map (·.name), venv₀.constants n = none := by
    intro n hn; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn; exact H.fresh t ht
  have hnp' : ∀ n ∈ types.map (·.name), Environment.primitives.contains n = false := by
    intro n hn; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn; exact H.nonPrim t ht
  refine TrExprS.not_mentions H.wf hns
    (Literal.toConstructor_anySub_of_fresh H.wf₀ H.prim₀ hfresh' H.new hnp' hp)
    (fun n b hb hn => ?_) ha hΔ (fun x hx => ?_) (hasIndOcc_eq _ _ ▸ hocc)
  · obtain ⟨_, h⟩ := H.wf₀.constants_of_inducts (H.inducts ▸ hb)
    cases h.symm.trans (hfresh' n hn)
  obtain ⟨A, hA⟩ := hvl x hx
  rw [hA]; rfl

theorem anySub_consumeTypeAnnotations' {p : Expr → Bool} {e : Expr} (h : e.anySub p = false) :
    e.consumeTypeAnnotations'.anySub p = false := by
  induction e using Lean.Expr.consumeTypeAnnotations'.induct with
  | case1 _ A _ ih | case2 _ A _ ih | case3 _ A ih | case4 _ A ih =>
    unfold Lean.Expr.consumeTypeAnnotations'
    simp only [Expr.anySub, Bool.or_eq_false_iff] at h
    exact ih (by simp_all)
  | case5 e h1 h2 h3 h4 =>
    unfold Lean.Expr.consumeTypeAnnotations'
    split <;> first | exact h | (exfalso; simp_all)

theorem _root_.Lean4Lean.VExpr.stripN_lift' (ρ : Lift) : ∀ (n : Nat) (E : VExpr),
    (E.lift' ρ).stripN n = (E.stripN n).lift' ρ
  | 0, _ => by simp [VExpr.stripN]
  | n + 1, .app (.app (.const c ls) A) v => by
    simp only [VExpr.lift', VExpr.stripN]; split <;> simp [VExpr.stripN_lift' ρ n A, VExpr.lift']
  | n + 1, .app (.const c ls) A => by
    simp only [VExpr.lift', VExpr.stripN]; split <;> simp [VExpr.stripN_lift' ρ n A, VExpr.lift']
  | n + 1, .bvar _ | n + 1, .sort _ | n + 1, .const .. | n + 1, .lam .. | n + 1, .forallE ..
  | n + 1, .proj .. => by simp [VExpr.lift', VExpr.stripN]
  | n + 1, .app (.bvar _) _ | n + 1, .app (.sort _) _ | n + 1, .app (.lam ..) _
  | n + 1, .app (.forallE ..) _ | n + 1, .app (.proj ..) _ => by simp [VExpr.lift', VExpr.stripN]
  | n + 1, .app (.app (.bvar _) _) _ | n + 1, .app (.app (.sort _) _) _
  | n + 1, .app (.app (.app ..) _) _ | n + 1, .app (.app (.lam ..) _) _
  | n + 1, .app (.app (.forallE ..) _) _ | n + 1, .app (.app (.proj ..) _) _ => by
    simp [VExpr.lift', VExpr.stripN]

/-- The environment defines each of the first `n` annotations at the head of `e` as returning its
first argument. -/
def _root_.Lean4Lean.VEnv.StripOKN (env : VEnv) : Nat → Expr → Prop
  | 0, _ => True
  | n + 1, .app (.app (.const ``optParam _) A) _ => env.Erases ``optParam 2 0 ∧ env.StripOKN n A
  | n + 1, .app (.app (.const ``autoParam _) A) _ => env.Erases ``autoParam 2 0 ∧ env.StripOKN n A
  | n + 1, .app (.const ``outParam _) A => env.Erases ``outParam 1 0 ∧ env.StripOKN n A
  | n + 1, .app (.const ``semiOutParam _) A => env.Erases ``semiOutParam 1 0 ∧ env.StripOKN n A
  | _ + 1, _ => False

theorem _root_.Lean4Lean.VEnv.StripOK.stripOKN {env : VEnv} {e : Expr} (h : env.StripOK e) :
    env.StripOKN e.annStrips e := by
  induction e using Lean.Expr.consumeTypeAnnotations'.induct with
  | case1 _ A _ ih | case2 _ A _ ih | case3 _ A ih | case4 _ A ih =>
    simp only [VEnv.StripOK] at h
    simp only [Lean.Expr.annStrips, VEnv.StripOKN]; exact ⟨h.1, ih h.2⟩
  | case5 e h1 h2 h3 h4 => rw [Lean.Expr.annStrips.eq_5 e h1 h2 h3 h4]; trivial

theorem _root_.Lean4Lean.VEnv.StripOKN.zeta {env : VEnv} {e : Expr} :
    ∀ {n : Nat}, env.StripOKN n e → env.StripOKN n e.zeta := by
  induction e using Lean.Expr.consumeTypeAnnotations'.induct with
  | case1 _ A _ ih | case2 _ A _ ih | case3 _ A ih | case4 _ A ih =>
    intro n h; cases n with
    | zero => trivial
    | succ n =>
      simp only [VEnv.StripOKN, Expr.zeta] at h ⊢; exact ⟨h.1, ih h.2⟩
  | case5 e h1 h2 h3 h4 =>
    intro n h; cases n with
    | zero => trivial
    | succ n => rw [VEnv.StripOKN.eq_6 env e n h1 h2 h3 h4] at h; exact h.elim

variable! (henv : VEnv.WF env) {Us : List Name} in
/-- A translation is definitionally equal to itself with as many annotations stripped as the
environment defines as returning their first argument. -/
theorem TrExprS.stripN_defeq [VEnv.Injective] {Δ : VLCtx} (hΔ : Δ.WF env Us.length) {e : Expr} :
    ∀ {n : Nat} {E : VExpr}, env.StripOKN n e → TrExprS env Us Δ e E →
      env.IsDefEqU Us.length Δ.toCtx E (E.stripN n) := by
  have hΓ := hΔ.toCtx
  induction e using Lean.Expr.consumeTypeAnnotations'.induct with
  | case1 _ A _ ih | case2 _ A _ ih =>
    intro n E hok H; cases n with
    | zero => let ⟨_, h⟩ := H.wf henv.ordered hΔ; exact ⟨_, by simpa [VExpr.stripN] using h⟩
    | succ n =>
      simp only [VEnv.StripOKN] at hok
      cases H with | app h1 h2 hf _ => cases hf with | app _ _ hc hA => cases hc with | const =>
      have := hok.1 _ _ _ [_, _] hΓ rfl ⟨_, h1.app h2⟩
      simpa [VExpr.stripN] using this.trans henv hΓ (ih hok.2 hA)
  | case3 _ A ih | case4 _ A ih =>
    intro n E hok H; cases n with
    | zero => let ⟨_, h⟩ := H.wf henv.ordered hΔ; exact ⟨_, by simpa [VExpr.stripN] using h⟩
    | succ n =>
      simp only [VEnv.StripOKN] at hok
      cases H with | app h1 h2 hc hA => cases hc with | const =>
      have := hok.1 _ _ _ [_] hΓ rfl ⟨_, h1.app h2⟩
      simpa [VExpr.stripN] using this.trans henv hΓ (ih hok.2 hA)
  | case5 e h1 h2 h3 h4 =>
    intro n E hok H; cases n with
    | zero => let ⟨_, h⟩ := H.wf henv.ordered hΔ; exact ⟨_, by simpa [VExpr.stripN] using h⟩
    | succ n => rw [VEnv.StripOKN.eq_6 env e n h1 h2 h3 h4] at hok; exact hok.elim

/-- The positions of its target a lift leaves out. -/
def _root_.Lean4Lean.Lift.Drops : Lift → Nat → Prop
  | .refl, _ => False
  | .skip _, 0 => True
  | .skip ρ, i + 1 => ρ.Drops i
  | .cons _, 0 => False
  | .cons ρ, i + 1 => ρ.Drops i

theorem keptLiftBy_drops (P : Nat → Bool) : ∀ (k i : Nat),
    (VConstructor.keptLiftBy P k).Drops i ↔ i < k ∧ P (k - 1 - i) = true
  | 0, i => by simp [VConstructor.keptLiftBy, Lift.Drops]
  | k + 1, 0 => by
    rw [VConstructor.keptLiftBy_succ]; cases hPk : P k <;> simp [Lift.Drops, hPk]
  | k + 1, i + 1 => by
    rw [VConstructor.keptLiftBy_succ]
    have := keptLiftBy_drops P k i
    have e : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    cases P k <;> simp only [ite_true, Bool.false_eq_true, ite_false, Lift.Drops, this, e] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- A variable of the target whose value skips every position a lift of contexts leaves out is
a variable of its source. -/
theorem _root_.Lean4Lean.VLCtx.FVLift'.mem_of_skips {Δ Δ' : VLCtx} {dk k : Nat} {ρ : Lift}
    (W : VLCtx.FVLift' Δ Δ' dk ρ k) (hdk : dk = 0) (hl : ∀ x ∈ Δ', ∃ A, x.2 = .vlam A) :
    ∀ {fv : FVarId} {v A : VExpr}, Δ'.find? (.inr fv) = some (v, A) →
      (∀ i, ρ.Drops i → v.Skips' 1 i) → fv ∈ Δ.fvars := by
  induction W with
  | refl => intro fv v A h _; exact VLCtx.find?_eq_some.1 ⟨_, h⟩
  | @skip_fvar Δ Δ' n fv' d W ih =>
    intro fv v A h hs
    obtain ⟨B, hB⟩ := hl _ (.head _)
    cases d with
    | vlet => cases hB
    | vlam B' =>
    by_cases hfv : fv'.1 = fv
    · subst hfv
      simp only [VLCtx.find?, VLCtx.next, beq_self_eq_true, if_true] at h
      cases h
      exact absurd (hs 0 (by simp [Lift.Drops, VLocalDecl.depth]))
        (by simp [VLocalDecl.value, VExpr.Skips'])
    · simp only [VLCtx.find?, VLCtx.next, beq_iff_eq, hfv, if_false] at h
      obtain ⟨⟨v₀, A₀⟩, h₀, he⟩ := Option.bind_eq_some_iff.1 h
      cases he
      refine ih hdk (fun x hx => hl x (.tail _ hx)) h₀ fun i hi => ?_
      have := hs (i + 1) (by simpa [Lift.Drops, VLocalDecl.depth] using hi)
      exact VExpr.skips'_liftN_one (Nat.zero_le _) (by simpa [VLocalDecl.depth] using this)
  | @cons_fvar Δ Δ' n fv' d hsub W ih =>
    intro fv v A h hs
    obtain ⟨B, hB⟩ := hl _ (.head _)
    cases d with
    | vlet => simp [VLocalDecl.lift'] at hB
    | vlam A' =>
    by_cases hfv : fv'.1 = fv
    · subst hfv; simp [VLCtx.fvars]
    · simp only [VLocalDecl.lift', VLCtx.find?, VLCtx.next, beq_iff_eq, hfv, if_false] at h
      obtain ⟨⟨v₀, A₀⟩, h₀, he⟩ := Option.bind_eq_some_iff.1 h
      cases he
      have := ih hdk (fun x hx => hl x (.tail _ hx)) h₀ fun i hi => by
        have := hs (i + 1) (by simpa [Lift.Drops, VLocalDecl.depth] using hi)
        exact VExpr.skips'_liftN_one (Nat.zero_le _) (by simpa [VLocalDecl.depth] using this)
      simp only [VLCtx.fvars_cons_some, List.mem_cons]; exact .inr this
  | cons_bvar => cases hdk

variable {env : VEnv} {Us : List Name} in
/-- A term without `let`s whose translation skips the positions a lift of contexts leaves out
mentions only variables of the lift's source. -/
theorem TrExprS.fvarsIn_of_skips {Δk Δs : VLCtx} {ρ : Lift} (W : VLCtx.FVLift' Δs Δk 0 ρ 0)
    (hl : ∀ x ∈ Δk, ∃ A, x.2 = .vlam A) {e : Expr} {E : VExpr} (H : TrExprS env Us Δk e E)
    (hlet : e.anySub (·.isLet) = false) (hs : ∀ i, ρ.Drops i → E.Skips' 1 i) :
    e.FVarsIn (· ∈ Δs.fvars) := by
  refine fvarsIn_iff.2 ⟨fun fv hfv => ?_, (fvarsIn_iff.1 H.fvarsIn).2⟩
  obtain ⟨⟨v, A⟩, hv⟩ := VLCtx.find?_eq_some.2 ((fvarsIn_iff.1 H.fvarsIn).1 fv hfv)
  refine W.mem_of_skips rfl hl hv fun i hi => ?_
  obtain ⟨v', A', h', hs'⟩ := H.fvars_skips hlet (hs i hi) fv hfv
  rw [hv] at h'; cases h'; exact hs'

theorem _root_.Lean4Lean.TypeChecker.MLCtx.mkForall'_isTele : ∀ (n : Nat) {m : TypeChecker.MLCtx}
    {fvs₂ : List FVarId} {tys₂ : List VExpr} {fvs₁ tys₁}, fvs₂.length = n →
    m.IsTele (fvs₁ ++ fvs₂) (tys₁ ++ tys₂) → fvs₂.length = tys₂.length → ∀ X hk,
    m.mkForall' fvs₂.length hk X = .foralls tys₂ X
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
    simp only [List.length_append, List.length_singleton, TypeChecker.MLCtx.mkForall']
    rw [TypeChecker.MLCtx.mkForall'_isTele n hn h' hlen, VExpr.foralls_append]; rfl

theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.length {m : TypeChecker.MLCtx} {fvs tys}
    (h : m.IsTele fvs tys) : m.length = fvs.length := by
  induction h with
  | nil => rfl
  | vlam _ ih => simp [TypeChecker.MLCtx.length, ih]

theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.fvarRevList : ∀ (n : Nat)
    {m : TypeChecker.MLCtx} {fvs₂ : List FVarId} {tys} {fvs₁ : List FVarId},
    fvs₂.length = n → m.IsTele (fvs₁ ++ fvs₂) tys → ∀ hk, m.fvarRevList n hk = fvs₂.reverse
  | 0, _, fvs₂, _, _, hn, _, _ => by obtain rfl := List.eq_nil_of_length_eq_zero hn; rfl
  | n + 1, m, fvs₂, tys, fvs₁, hn, h, hk => by
    obtain ⟨fvs₂, fv, rfl⟩ : ∃ a b, fvs₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat fvs₂).resolve_left (by rintro rfl; simp at hn)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hn
    rw [← List.append_assoc] at h
    obtain ⟨tys', ty, rfl⟩ : ∃ a b, tys = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat tys).resolve_left (by rintro rfl; have := h.length_eq; simp at this)
    obtain ⟨name, ty', bi, m', rfl, h'⟩ := h.snoc_inv
    simp only [TypeChecker.MLCtx.fvarRevList, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append]
    rw [TypeChecker.MLCtx.IsTele.fvarRevList n hn h']

/-- Closing over the top variables of a telescope context, through any local context that
declares them alike. -/
theorem mkForall_tele {lctx : LocalContext} {env : VEnv} {Us : List Name} {E : TypeChecker.MLCtx}
    (henv : env.WF) (hwf : E.WF env Us)
    {fvs₁ fvs₂ : List FVarId} {tys₁ tys₂ : List VExpr} (hT : E.IsTele (fvs₁ ++ fvs₂) (tys₁ ++ tys₂))
    (hlen : fvs₂.length = tys₂.length)
    (hag : ∀ x ∈ fvs₂, (lctx.find? x).map LocalDecl.erase = (E.lctx.find? x).map LocalDecl.erase)
    {e : Expr} {e' : VExpr} (he : TrExprS env Us E.vlctx e e')
    (heT : env.IsType Us.length E.vlctx.toCtx e') :
    ∃ hk, lctx.mkForall (fvs₂.map .fvar).toArray e = E.mkForall fvs₂.length hk e ∧
      TrExprS env Us (E.dropN fvs₂.length hk).vlctx (E.mkForall fvs₂.length hk e)
        (.foralls tys₂ e') ∧
      env.IsType Us.length (E.dropN fvs₂.length hk).vlctx.toCtx (.foralls tys₂ e') := by
  have hk : fvs₂.length ≤ E.length := by rw [hT.length]; simp
  refine ⟨hk, ?_, ?_⟩
  · have h1 := TypeChecker.mkForall_agree (b := e) hag
    have h2 := hwf.mkForall_eq (arr := (fvs₂.map .fvar).toArray) (e := e) fvs₂.length hk (by
      rw [hT.fvarRevList fvs₂.length rfl hk]; simp [List.map_reverse])
      (E.noBV ▸ he.closed).looseBVarRange_zero
    exact h1.trans h2
  · have := hwf.mkForall_trS henv he heT fvs₂.length hk
    rwa [TypeChecker.MLCtx.mkForall'_isTele fvs₂.length rfl hT hlen] at this

/-- Bound variables of the types `As`, the last on top, as a context. -/
def bvCtx (As : List VExpr) : VLCtx := (As.map fun A => ((none : Option (FVarId × List FVarId)),
  VLocalDecl.vlam A)).reverse

@[simp] theorem bvCtx_nil : bvCtx [] = [] := rfl

theorem bvCtx_snoc (As : List VExpr) (A : VExpr) :
    bvCtx (As ++ [A]) = (none, .vlam A) :: bvCtx As := by simp [bvCtx]

@[simp] theorem bvCtx_length (As : List VExpr) : (bvCtx As).length = As.length := by
  simp [bvCtx]

theorem VLCtx.Abstract.ofBV {Δ₀ : VLCtx} {v₀ : FVarId} {deps : List FVarId} {d₀ : VLocalDecl} :
    ∀ (Δbv : VLCtx), (∀ x ∈ Δbv, x.1 = none ∧ ∃ A, x.2 = .vlam A) →
      VLCtx.Abstract Δ₀ v₀ d₀ Δbv.length Δbv.length (Δbv ++ (some (v₀, deps), d₀) :: Δ₀)
        (Δbv ++ (none, d₀) :: Δ₀)
  | [], _ => .zero
  | (o, d) :: Δbv, h => by
    obtain ⟨rfl, A, rfl⟩ := h _ (.head _)
    exact .succ (d := .vlam A) (VLCtx.Abstract.ofBV Δbv fun x hx => h x (.tail _ hx))

/-- Abstracting the variables on top of a telescope context, under bound variables. -/
theorem _root_.Lean4Lean.TrExprS.abstractTop {env : VEnv} {Us : List Name} :
    ∀ (n : Nat) {m : TypeChecker.MLCtx} {fvs₁ xs : List FVarId} {tys₁ xtys : List VExpr},
    m.IsTele (fvs₁ ++ xs) (tys₁ ++ xtys) → xs.length = n → xtys.length = n →
    (fvs₁ ++ xs).Nodup → (hn : n ≤ m.length) →
    ∀ (Δbv : VLCtx), (∀ x ∈ Δbv, x.1 = none ∧ ∃ A, x.2 = .vlam A) →
    ∀ {e : Expr} {e' : VExpr}, TrExprS env Us (Δbv ++ m.vlctx) e e' →
      TrExprS env Us (Δbv ++ bvCtx xtys ++ (m.dropN n hn).vlctx) (e.abstractList xs Δbv.length) e'
  | 0, _, _, xs, _, xtys, _, h1, h2, _, _, Δbv, _, e, e', H => by
    obtain rfl := List.eq_nil_of_length_eq_zero h1
    obtain rfl := List.eq_nil_of_length_eq_zero h2
    simpa [TypeChecker.MLCtx.dropN] using H
  | n + 1, m, fvs₁, xs, tys₁, xtys, hT, h1, h2, hnd, hn, Δbv, hbv, e, e', H => by
    obtain ⟨xs, x, rfl⟩ : ∃ a b, xs = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat xs).resolve_left (by rintro rfl; simp at h1)
    obtain ⟨xtys, A, rfl⟩ : ∃ a b, xtys = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat xtys).resolve_left (by rintro rfl; simp at h2)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h1 h2
    rw [← List.append_assoc, ← List.append_assoc] at hT
    obtain ⟨name, ty, bi, m', rfl, hT'⟩ := hT.snoc_inv
    have W := VLCtx.Abstract.ofBV (Δ₀ := m'.vlctx) (v₀ := x) (deps := ty.fvarsList)
      (d₀ := .vlam A) Δbv hbv
    have H1 := H.abstract W
    have hbv' : ∀ y ∈ Δbv ++ [((none : Option (FVarId × List FVarId)), VLocalDecl.vlam A)],
        y.1 = none ∧ ∃ A, y.2 = .vlam A := by
      intro y hy; rcases List.mem_append.1 hy with hy | hy
      · exact hbv y hy
      · simp at hy; subst hy; exact ⟨rfl, _, rfl⟩
    have hnd' : (fvs₁ ++ xs).Nodup := by
      rw [← List.append_assoc] at hnd; exact (List.nodup_append.1 hnd).1
    have H2 := TrExprS.abstractTop n hT' h1 h2 hnd' (by simp [TypeChecker.MLCtx.length] at hn; omega)
      (Δbv ++ [(none, .vlam A)]) hbv' (by simpa using H1)
    have hx : x ∉ xs := by
      intro h; rw [← List.append_assoc] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ (List.mem_append_right _ h) _ (.head _) rfl
    rw [Expr.abstractList_append]
    simp only [Expr.abstractList]
    rw [Expr.abstract1_abstractList hx]
    simpa [bvCtx_snoc, TypeChecker.MLCtx.dropN] using H2

theorem _root_.Lean.Expr.abstractRange_fvars (xs : List FVarId) (e : Expr) (i : Nat) :
    e.abstractRange i (xs.map Expr.fvar).toArray = e.abstract' (xs.take i) := by
  simp only [Expr.abstractRange_eq, List.extract_toArray, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero, ← List.map_take]
  rw [show ((List.take i xs).map Expr.fvar).toArray = ⟨(List.take i xs).map Expr.fvar⟩ from rfl,
    Expr.abstract_eq']

theorem _root_.Lean.Expr.abstract_fvars (xs : List FVarId) (e : Expr) :
    e.abstract (xs.map Expr.fvar).toArray = e.abstract' xs := by
  rw [show (xs.map Expr.fvar).toArray = ⟨xs.map Expr.fvar⟩ from rfl, Expr.abstract_eq']

theorem _root_.Lean4Lean.VExpr.inst_bvar0_liftN (e : VExpr) :
    ∀ k : Nat, (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e with
  | bvar i =>
    intro k
    simp only [VExpr.liftN, liftVar, VExpr.inst, VExpr.instVar]
    by_cases h1 : i < k + 1
    · rw [if_pos h1]
      by_cases h2 : i = k
      · subst h2; simp [VExpr.liftN, liftVar]
      · rw [if_neg h2, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
      simp only [VExpr.bvar.injEq]; omega
  | sort _ => intro _; rfl
  | const _ _ => intro _; rfl
  | app f a ih1 ih2 => intro k; simp [VExpr.liftN, VExpr.inst, ih1, ih2]
  | lam A b ih1 ih2 => intro k; simp [VExpr.liftN, VExpr.inst, ih1, ih2]
  | forallE A b ih1 ih2 => intro k; simp [VExpr.liftN, VExpr.inst, ih1, ih2]
  | proj _ _ e ih => intro k; simp [VExpr.liftN, VExpr.inst, ih]

theorem _root_.Lean4Lean.VLCtx.instN_fvar_under {env : VEnv} {Us : List Name} (henv : env.Ordered)
    {Δ₀ : VLCtx} {a : FVarId} {deps : List FVarId} {A₀ : VExpr} :
    ∀ (Δbv : VLCtx), (∀ x ∈ Δbv, x.1 = none ∧ ∃ A, x.2 = .vlam A) →
      VLCtx.WF env Us.length (Δbv ++ (some (a, deps), .vlam A₀) :: Δ₀) →
      ∀ {e : Expr} {e' : VExpr},
        TrExprS env Us (Δbv ++ (none, .vlam A₀) :: Δ₀) e e' →
        TrExprS env Us (Δbv ++ (some (a, deps), .vlam A₀) :: Δ₀) (e.instantiate1' (.fvar a) Δbv.length) e' := by
  intro Δbv hbv hwf e e' H
  have build : ∀ (Γbv : VLCtx), (∀ x ∈ Γbv, x.1 = none ∧ ∃ A, x.2 = .vlam A) →
      VLCtx.WF env Us.length (Γbv ++ (some (a, deps), .vlam A₀) :: Δ₀) →
      ∃ Δmid : VLCtx,
        VLCtx.FVLift' (Γbv ++ (none, .vlam A₀) :: Δ₀) Δmid (Γbv.length + 1) (Lift.skip .refl) (Γbv.length + 1) ∧
        VLCtx.WF env Us.length Δmid ∧
        VLCtx.InstN ((some (a, deps), .vlam A₀) :: Δ₀) (.bvar 0) (A₀.liftN 1) Γbv.length Γbv.length
          Δmid (Γbv ++ (some (a, deps), .vlam A₀) :: Δ₀) := by
    intro Γbv hbv' hwf'
    induction Γbv with
    | nil =>
      refine ⟨(none, .vlam (A₀.liftN 1)) :: (some (a, deps), .vlam A₀) :: Δ₀, ?_, ?_, .zero⟩
      · have h1 := VLCtx.FVLift'.cons_bvar (.vlam A₀) (.skip_fvar (a, deps) (.vlam A₀) (VLCtx.FVLift'.refl (Δ := Δ₀)))
        have hlift : A₀.lift' Lift.refl.skip = A₀.liftN 1 := by
          simpa [Lift.skipN, Lift.consN] using VExpr.lift'_consN_skipN (e := A₀) (n := 1) (k := 0)
        simpa [VLocalDecl.lift', VLocalDecl.depth, Lift.skipN, Lift.consN, hlift] using h1
      · exact ⟨hwf', nofun, hwf'.2.2.weakN henv .one⟩
    | cons x Γbv ih =>
      obtain ⟨o, d⟩ := x
      obtain ⟨rfl, A, rfl⟩ := hbv' _ (.head _)
      obtain ⟨Δmid, hW, hMwf, hInst⟩ := ih (fun y hy => hbv' y (.tail _ hy)) hwf'.1
      have hAl : (A.liftN 1 (Γbv.length + 1)).inst (.bvar 0) Γbv.length = A :=
        VExpr.inst_bvar0_liftN A Γbv.length
      refine ⟨(none, .vlam (A.liftN 1 (Γbv.length + 1))) :: Δmid, ?_, ?_, ?_⟩
      · have h1 := hW.cons_bvar (.vlam A)
        have hlift : A.lift' (Lift.refl.skip.consN Γbv.length).cons = A.liftN 1 (Γbv.length + 1) := by
          simpa [Lift.skipN, Lift.consN] using VExpr.lift'_consN_skipN (e := A) (n := 1) (k := Γbv.length + 1)
        simpa [VLocalDecl.lift', VLocalDecl.depth, hlift] using h1
      · refine ⟨hMwf, nofun, ?_⟩
        have hctx : VLCtx.toCtx (Γbv ++ (some (a, deps), .vlam A₀) :: Δ₀) =
            VLCtx.toCtx (Γbv ++ (none, .vlam A₀) :: Δ₀) := by
          clear hW hMwf hInst ih hbv' hwf' hAl
          induction Γbv with
          | nil => rfl
          | cons y Γbv ih' => rcases y with ⟨o, d⟩; cases d <;> simp [VLCtx.toCtx, ih']
        have hAt : env.IsType Us.length (VLCtx.toCtx (Γbv ++ (none, .vlam A₀) :: Δ₀)) A := hctx ▸ hwf'.2.2
        have h1 := hAt.weak' henv hW.toCtx
        have hlift : A.lift' (Lift.refl.skip.consN Γbv.length).cons = A.liftN 1 (Γbv.length + 1) := by
          simpa [Lift.skipN, Lift.consN] using VExpr.lift'_consN_skipN (e := A) (n := 1) (k := Γbv.length + 1)
        show env.IsType Us.length Δmid.toCtx (A.liftN 1 (Γbv.length + 1))
        simpa [Lift.consN, hlift] using h1
      · simpa [VLocalDecl.inst, VLocalDecl.depth, hAl] using
          hInst.succ (d := .vlam (A.liftN 1 (Γbv.length + 1)))
  obtain ⟨Δmid, hW, hMwf, hInst⟩ := build Δbv hbv hwf
  have h1 := H.weakFV' henv hW hMwf
  have hf : TrExprS env Us ((some (a, deps), .vlam A₀) :: Δ₀) (.fvar a) (.bvar 0) :=
    .fvar (by simp [VLCtx.find?, VLCtx.next]; exact ⟨rfl, rfl⟩)
  have h2 := hf.instN henv (.bvar .zero) hInst h1
  have hl : e'.lift' ((Lift.skip .refl).consN (Δbv.length + 1)) = e'.liftN 1 (Δbv.length + 1) := by
    simpa [Lift.skipN] using VExpr.lift'_consN_skipN (e := e') (n := 1) (k := Δbv.length + 1)
  rw [hl, VExpr.inst_bvar0_liftN] at h2
  exact h2

theorem _root_.Lean.Expr.instantiate1'_instantiate1'_gt {a b : Expr}
    (ha : a.looseBVarRange' = 0) (hb : b.looseBVarRange' = 0) :
    ∀ (e : Expr) {k j : Nat}, k ≤ j →
      (e.instantiate1' b k).instantiate1' a j = (e.instantiate1' a (j + 1)).instantiate1' b k
  | .bvar i, k, j, hkj => by
    have ha0 : ∀ n, a.liftLooseBVars' 0 n = a := fun n =>
      Expr.liftLooseBVars_eq_self (by simp [ha])
    have hb0 : ∀ n, b.liftLooseBVars' 0 n = b := fun n =>
      Expr.liftLooseBVars_eq_self (by simp [hb])
    simp only [Expr.instantiate1']
    by_cases h1 : i < k
    · rw [if_pos h1, if_pos (by omega : i < j + 1)]
      simp only [Expr.instantiate1', if_pos (by omega : i < j), if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : i = k
      · subst h2
        rw [if_pos rfl, if_pos (by omega : i < j + 1)]
        simp only [Expr.instantiate1', if_neg (Nat.lt_irrefl i), if_pos rfl, hb0]
        exact Expr.instantiate1'_eq_self (by simp [hb])
      · rw [if_neg h2]
        by_cases h3 : i < j + 1
        · rw [if_pos h3]
          simp only [Expr.instantiate1', if_pos (by omega : i - 1 < j), if_neg h1, if_neg h2]
        · rw [if_neg h3]
          by_cases h4 : i = j + 1
          · subst h4
            rw [if_pos rfl]
            simp only [Expr.instantiate1', if_neg (by omega : ¬j + 1 - 1 < j),
              if_pos (by omega : j + 1 - 1 = j), ha0]
            exact (Expr.instantiate1'_eq_self (by simp [ha])).symm
          · rw [if_neg h4]
            simp only [Expr.instantiate1', if_neg (by omega : ¬i - 1 < j),
              if_neg (by omega : i - 1 ≠ j), if_neg (by omega : ¬i - 1 < k),
              if_neg (by omega : i - 1 ≠ k)]
  | .fvar _, _, _, _ | .mvar _, _, _, _ | .sort _, _, _, _ | .const .., _, _, _
  | .lit _, _, _, _ => rfl
  | .app f x, k, j, hkj => by
    simp only [Expr.instantiate1',
      instantiate1'_instantiate1'_gt ha hb f hkj, instantiate1'_instantiate1'_gt ha hb x hkj]
  | .lam _ d x _, k, j, hkj | .forallE _ d x _, k, j, hkj => by
    simp only [Expr.instantiate1',
      instantiate1'_instantiate1'_gt ha hb d hkj,
      instantiate1'_instantiate1'_gt ha hb x (Nat.succ_le_succ hkj)]
  | .letE _ d v x _, k, j, hkj => by
    simp only [Expr.instantiate1',
      instantiate1'_instantiate1'_gt ha hb d hkj,
      instantiate1'_instantiate1'_gt ha hb v hkj,
      instantiate1'_instantiate1'_gt ha hb x (Nat.succ_le_succ hkj)]
  | .mdata _ x, k, j, hkj | .proj _ _ x, k, j, hkj => by
    simp only [Expr.instantiate1', instantiate1'_instantiate1'_gt ha hb x hkj]

theorem _root_.Lean.Expr.instantiateList_instantiate1'_comm {a : Expr} (ha : a.looseBVarRange' = 0) :
    ∀ (as : List Expr), (∀ b ∈ as, b.looseBVarRange' = 0) →
      ∀ (e : Expr) (k : Nat),
      (e.instantiateList as k).instantiate1' a k =
      (e.instantiate1' a (k + as.length)).instantiateList as k
  | [], _, e, k => by simp
  | b :: as, has, e, k => by
    simp only [Expr.instantiateList, List.length_cons]
    rw [instantiateList_instantiate1'_comm ha as (fun x hx => has x (.tail _ hx)) (e.instantiate1' b k) k]
    congr 1
    exact Expr.instantiate1'_instantiate1'_gt ha (has b (.head _)) e (Nat.le_add_right k as.length)

/-- Instantiating the top bound variables `bvCtx xtys` with the free variables `xs` of a telescope
context `m` recovers the same translation in `m.vlctx`. -/
theorem _root_.Lean4Lean.TrExprS.instantiateTop {env : VEnv} {Us : List Name} (henv : env.Ordered) :
    ∀ (n : Nat) {m : TypeChecker.MLCtx} {fvs₁ xs : List FVarId} {tys₁ xtys : List VExpr},
    m.IsTele (fvs₁ ++ xs) (tys₁ ++ xtys) → m.WF env Us →
    xs.length = n → xtys.length = n → (hn : n ≤ m.length) →
    ∀ {e : Expr} {e' : VExpr},
      TrExprS env Us (bvCtx xtys ++ (m.dropN n hn).vlctx) e e' →
      TrExprS env Us m.vlctx (e.instantiateRev (xs.map .fvar).toArray) e' := by
  intro n
  induction n with
  | zero =>
    intro m fvs₁ xs tys₁ xtys _ _ h1 h2 _ e e' H
    obtain rfl := List.eq_nil_of_length_eq_zero h1
    obtain rfl := List.eq_nil_of_length_eq_zero h2
    simpa [TypeChecker.MLCtx.dropN, Expr.instantiateRev_eq_instantiate'] using H
  | succ n ih =>
    intro m fvs₁ xs tys₁ xtys hT hwf h1 h2 hn e e' H
    cases xs with
    | nil => simp at h1
    | cons x xs =>
    cases xtys with
    | nil => simp at h2
    | cons A xtys =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    have hT' : m.IsTele ((fvs₁ ++ [x]) ++ xs) ((tys₁ ++ [A]) ++ xtys) := by simpa using hT
    have hle1 : n ≤ m.length := Nat.le_of_succ_le hn
    obtain ⟨hk', hsub⟩ := hT'.dropN' n (by simp; omega)
    have hlenA : ((tys₁ ++ [A]) ++ xtys).length - n = tys₁.length + 1 := by simp; omega
    have hlenF : fvs₁.length = tys₁.length := by
      have := hT.length_eq; simp [h1, h2] at this; exact this
    rw [hlenA, List.take_append_of_le_length (by simp [hlenF]),
      List.take_of_length_le (by simp [hlenF]),
      List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)] at hsub
    obtain ⟨name, ty, bi, m₀, hm₀, -⟩ := hsub.snoc_inv
    have hdrop : m.dropN (n + 1) hn = m₀ := by
      rw [← TypeChecker.MLCtx.dropN_dropN m n 1 hle1 (by rw [hm₀]; simp [TypeChecker.MLCtx.length])]
      simp [hm₀, TypeChecker.MLCtx.dropN]
    have hbv : ∀ y ∈ bvCtx xtys, y.1 = none ∧ ∃ B, y.2 = .vlam B := by
      intro y hy; simp only [bvCtx, List.mem_reverse, List.mem_map] at hy
      obtain ⟨B, -, rfl⟩ := hy; exact ⟨rfl, B, rfl⟩
    have hwf_under : VLCtx.WF env Us.length (bvCtx xtys ++ (m.dropN n hle1).vlctx) := by
      have hwf_m : (m.dropN n hle1).WF env Us := hwf.dropN n hle1
      have hte : env.IsTele Us.length (m.dropN n hle1).vlctx.toCtx xtys := by
        have hfull := hT'.isTele hwf
        have h2' := (VEnv.IsTele.append_inv hfull).2
        have hm' : (m.dropN n hle1).vlctx.toCtx = (tys₁ ++ [A]).reverse := by
          rw [TypeChecker.MLCtx.dropN_congr rfl hle1 hk']; exact hsub.toCtx
        simpa [hm'] using h2'
      clear H ih hT hT' h1 h2 hm₀ hdrop hsub
      generalize m.dropN n hle1 = m1 at hwf_m hte
      have go : ∀ (As : List VExpr) (Δ : VLCtx), Δ.WF env Us.length →
          env.IsTele Us.length Δ.toCtx As → (bvCtx As ++ Δ).WF env Us.length := by
        intro As
        induction As with
        | nil => intro Δ h _; exact h
        | cons B As ih' =>
          intro Δ h hte'
          cases hte' with | cons hB hAs =>
          have h1' : VLCtx.WF env Us.length ((none, .vlam B) :: Δ) := ⟨h, nofun, hB⟩
          have h2' := ih' ((none, .vlam B) :: Δ) h1' hAs
          simpa [bvCtx] using h2'
      exact go xtys m1.vlctx hwf_m.tr.wf hte
    have hH1 : TrExprS env Us (bvCtx xtys ++ (none, .vlam A) :: m₀.vlctx) e e' := by
      rw [hdrop] at H
      simpa [bvCtx] using H
    have hH2 : TrExprS env Us (bvCtx xtys ++ (m.dropN n hle1).vlctx)
        (e.instantiate1' (.fvar x) xtys.length) e' := by
      rw [hm₀] at hwf_under ⊢
      have := VLCtx.instN_fvar_under henv (bvCtx xtys) hbv hwf_under hH1
      simpa [bvCtx_length] using this
    have hH3 := ih hT' hwf h1 h2 hle1 hH2
    have heq : (e.instantiate1' (.fvar x) xtys.length).instantiateRev (xs.map .fvar).toArray =
        e.instantiateRev ((x :: xs).map .fvar).toArray := by
      rw [Expr.instantiateRev_eq_instantiateList (by simp [Expr.looseBVarRange']),
        Expr.instantiateRev_eq_instantiateList (by simp [Expr.looseBVarRange'])]
      simp only [List.map_cons, List.toList_toArray, List.reverse_cons, Expr.instantiateList_append,
        Expr.instantiateList]
      rw [Expr.instantiateList_instantiate1'_comm (by rfl) (xs.map Expr.fvar).reverse
        (by simp [Expr.looseBVarRange']) e 0]
      simp [h1, h2]
    rwa [heq] at hH3

/-- Free of the names `B`. -/
def BFree (B : Name → Prop) : Supp := ⟨fun _ => True, fun _ => True, fun n => ¬B n⟩

theorem _root_.Lean.Literal.SuppIn.and {C₁ C₂ : Name → Prop} {l : Literal}
    (h₁ : l.SuppIn C₁) (h₂ : l.SuppIn C₂) : l.SuppIn fun n => C₁ n ∧ C₂ n := by
  cases l <;> simp_all [Literal.SuppIn]

theorem _root_.Lean.Expr.SuppIn.inter {F F' : FVarId → Prop} {L L' C₁ C₂ : Name → Prop} :
    ∀ {e : Expr}, e.SuppIn ⟨F, L, C₁⟩ → e.SuppIn ⟨F', L', C₂⟩ →
      e.SuppIn ⟨F, L, fun n => C₁ n ∧ C₂ n⟩ := by
  intro e
  induction e with
  | lit l => exact fun h₁ h₂ => Literal.SuppIn.and h₁ h₂
  | const _ _ => exact fun h₁ h₂ => ⟨⟨h₁.1, h₂.1⟩, h₁.2⟩
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    exact fun h₁ h₂ => ⟨ih1 h₁.1 h₂.1, ih2 h₁.2 h₂.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    exact fun h₁ h₂ => ⟨ih1 h₁.1 h₂.1, ih2 h₁.2.1 h₂.2.1, ih3 h₁.2.2 h₂.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact fun h₁ h₂ => ih h₁ h₂
  | _ => exact fun h₁ _ => h₁

theorem _root_.Lean.Expr.SuppIn.and {S : Supp} {B : Name → Prop} {e : Expr}
    (h₁ : e.SuppIn S) (h₂ : e.SuppIn (BFree B)) :
    e.SuppIn ⟨S.fv, S.lvl, fun n => S.const n ∧ ¬B n⟩ :=
  Expr.SuppIn.inter (F := S.fv) (L := S.lvl) h₁ h₂

theorem _root_.Lean.ConstantInfo.SuppIn.and {C₁ C₂ : Name → Prop} {ci : ConstantInfo}
    (h₁ : ci.SuppIn C₁) (h₂ : ci.SuppIn C₂) : ci.SuppIn fun n => C₁ n ∧ C₂ n := by
  have hS {e : Expr} (e₁ : e.SuppIn ⟨fun _ => False, (· ∈ ci.levelParams), C₁⟩)
      (e₂ : e.SuppIn ⟨fun _ => False, (· ∈ ci.levelParams), C₂⟩) :
      e.SuppIn ⟨fun _ => False, (· ∈ ci.levelParams), fun n => C₁ n ∧ C₂ n⟩ :=
    Expr.SuppIn.inter e₁ e₂
  obtain ⟨t₁, r₁⟩ := h₁
  obtain ⟨t₂, r₂⟩ := h₂
  refine ⟨hS t₁ t₂, ?_⟩
  cases ci <;> simp_all
  all_goals first
    | exact hS r₁ r₂
    | exact fun c hc => ⟨r₁ c hc, r₂ c hc⟩
    | exact ⟨⟨r₁.1, r₂.1⟩, fun r hr => hS (r₁.2 r hr) (r₂.2 r hr)⟩
    | skip

theorem _root_.Lean.Expr.SuppIn.consumeTypeAnnotations' {S : Supp} {e : Expr} (h : e.SuppIn S) :
    e.consumeTypeAnnotations'.SuppIn S := by
  induction e using Lean.Expr.consumeTypeAnnotations'.induct with
  | case1 _ A _ ih | case2 _ A _ ih | case3 _ A ih | case4 _ A ih =>
    unfold Lean.Expr.consumeTypeAnnotations'
    exact ih (by simp_all [Expr.SuppIn])
  | case5 e h1 h2 h3 h4 =>
    unfold Lean.Expr.consumeTypeAnnotations'
    split <;> first | exact h | (exfalso; simp_all)

theorem _root_.Lean.Expr.SuppIn.abstract1_bfree {B : Name → Prop} {fv : FVarId} :
    ∀ (e : Expr) (k : Nat), e.SuppIn (BFree B) → (e.abstract1 fv k).SuppIn (BFree B)
  | .bvar _, _, _ | .mvar _, _, _ => trivial
  | .sort _, _, h | .lit _, _, h => by simpa [Expr.abstract1] using h
  | .const .., _, h => by simpa [Expr.abstract1] using h
  | .fvar _, _, _ => by unfold Expr.abstract1; split <;> trivial
  | .app f a, k, ⟨h1, h2⟩ => ⟨abstract1_bfree f k h1, abstract1_bfree a k h2⟩
  | .lam _ d b _, k, ⟨h1, h2⟩ | .forallE _ d b _, k, ⟨h1, h2⟩ =>
    ⟨abstract1_bfree d k h1, abstract1_bfree b (k + 1) h2⟩
  | .letE _ d v b _, k, ⟨h1, h2, h3⟩ =>
    ⟨abstract1_bfree d k h1, abstract1_bfree v k h2, abstract1_bfree b (k + 1) h3⟩
  | .mdata _ e, k, h | .proj _ _ e, k, h => abstract1_bfree e k h

theorem _root_.Lean.Expr.SuppIn.lowerLooseBVars'_bfree {B : Name → Prop} :
    ∀ (e : Expr) (s d : Nat), e.SuppIn (BFree B) → (e.lowerLooseBVars' s d).SuppIn (BFree B)
  | .bvar _, _, _, _ => by simp only [Expr.lowerLooseBVars']; split <;> trivial
  | .mvar _, _, _, _ | .fvar _, _, _, _ => by simp [Expr.lowerLooseBVars', Expr.SuppIn, BFree]
  | .sort _, _, _, h | .lit _, _, _, h | .const .., _, _, h => by simpa [Expr.lowerLooseBVars'] using h
  | .app f a, s, d, ⟨h1, h2⟩ => by
    simp only [Expr.lowerLooseBVars']; split
    · exact ⟨h1, h2⟩
    · exact ⟨lowerLooseBVars'_bfree f s d h1, lowerLooseBVars'_bfree a s d h2⟩
  | .lam _ ty b _, s, d, ⟨h1, h2⟩ | .forallE _ ty b _, s, d, ⟨h1, h2⟩ => by
    simp only [Expr.lowerLooseBVars']; split
    · exact ⟨h1, h2⟩
    · exact ⟨lowerLooseBVars'_bfree ty s d h1, lowerLooseBVars'_bfree b (s + 1) d h2⟩
  | .letE _ ty v b _, s, d, ⟨h1, h2, h3⟩ => by
    simp only [Expr.lowerLooseBVars']; split
    · exact ⟨h1, h2, h3⟩
    · exact ⟨lowerLooseBVars'_bfree ty s d h1, lowerLooseBVars'_bfree v s d h2,
        lowerLooseBVars'_bfree b (s + 1) d h3⟩
  | .mdata _ e, s, d, h | .proj _ _ e, s, d, h => by
    simp only [Expr.lowerLooseBVars']; split
    · exact h
    · exact lowerLooseBVars'_bfree e s d h

theorem _root_.Lean.Expr.SuppIn.abstract'_bfree {B : Name → Prop} {xs : List FVarId} :
    ∀ (e : Expr) (k : Nat), e.SuppIn (BFree B) → (e.abstract' xs k).SuppIn (BFree B)
  | .bvar _, _, _ | .mvar _, _, _ => trivial
  | .sort _, _, h | .lit _, _, h => by simpa [Expr.abstract'] using h
  | .const .., _, h => by simpa [Expr.abstract'] using h
  | .fvar _, _, _ => by simp only [Expr.abstract']; split <;> trivial
  | .app f a, k, ⟨h1, h2⟩ => ⟨abstract'_bfree f k h1, abstract'_bfree a k h2⟩
  | .lam _ d b _, k, ⟨h1, h2⟩ | .forallE _ d b _, k, ⟨h1, h2⟩ =>
    ⟨abstract'_bfree d k h1, abstract'_bfree b (k + 1) h2⟩
  | .letE _ d v b _, k, ⟨h1, h2, h3⟩ =>
    ⟨abstract'_bfree d k h1, abstract'_bfree v k h2, abstract'_bfree b (k + 1) h3⟩
  | .mdata _ e, k, h | .proj _ _ e, k, h => abstract'_bfree e k h

theorem _root_.Lean.Expr.SuppIn.abstract_fvars_bfree {B : Name → Prop} {xs : List FVarId} {e : Expr}
    (h : e.SuppIn (BFree B)) : (e.abstract (xs.map .fvar).toArray).SuppIn (BFree B) := by
  rw [Expr.abstract_fvars]; exact Expr.SuppIn.abstract'_bfree e 0 h

theorem _root_.Lean.Expr.SuppIn.instantiateRev_fvars_bfree {B : Name → Prop} {xs : List FVarId}
    {e : Expr} (h : e.SuppIn (BFree B)) :
    (e.instantiateRev (xs.map .fvar).toArray).SuppIn (BFree B) :=
  Expr.SuppIn.instantiateRev (fun a ha => by
    rw [← Array.mem_toList_iff] at ha
    simp only [List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha; trivial) h

theorem _root_.Lean4Lean.TypeChecker.MLCtx.mkForall_suppIn_bfree {env : VEnv} {Us : List Name}
    {B : Name → Prop} :
    ∀ (n : Nat) {m : TypeChecker.MLCtx} (hn : n ≤ m.length) {e : Expr},
      m.WF env Us →
      (∀ fv d, m.lctx.find? fv = some d → d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) →
      e.SuppIn (BFree B) → (m.mkForall n hn e).SuppIn (BFree B)
  | 0, _, _, _, _, _, he => he
  | n + 1, .vlam fv name ty ty' bi m', hn, e, ⟨hwf', hfr, _, _⟩, hctx, he => by
    have hty : ty.SuppIn (BFree B) := by
      have h1 := hctx fv (.cdecl m'.lctx.decls.size fv name ty bi .default)
        (by show (m'.lctx.mkLocalDecl _ _ _ _).find? fv = _; rw [LocalContext.find?_mkLocalDecl hwf'.tr.1 hfr]; simp)
      exact h1.1
    refine TypeChecker.MLCtx.mkForall_suppIn_bfree n (Nat.le_of_succ_le_succ hn) hwf' (fun fv' d hd => ?_)
      ⟨hty, Expr.SuppIn.abstract1_bfree e 0 he⟩
    have hne : fv ≠ fv' := fun h => by rw [← h, hfr] at hd; cases hd
    exact hctx fv' d (by
      show (m'.lctx.mkLocalDecl _ _ _ _).find? fv' = _
      rw [LocalContext.find?_mkLocalDecl hwf'.tr.1 hfr, if_neg (by simpa using hne)]
      exact hd)
  | n + 1, .vlet fv name ty v ty' v' m', hn, e, ⟨hwf', hfr, _, _, _⟩, hctx, he => by
    have htv : ty.SuppIn (BFree B) ∧ v.SuppIn (BFree B) := by
      have h1 := hctx fv (.ldecl m'.lctx.decls.size fv name ty v false default)
        (by show (m'.lctx.mkLetDecl _ _ _ _ _).find? fv = _; rw [LocalContext.find?_mkLetDecl hwf'.tr.1 hfr]; simp)
      exact ⟨h1.1, by simpa [LocalDecl.value'] using h1.2⟩
    refine TypeChecker.MLCtx.mkForall_suppIn_bfree n (Nat.le_of_succ_le_succ hn) hwf' (fun fv' d hd => ?_) ?_
    · have hne : fv ≠ fv' := fun h => by rw [← h, hfr] at hd; cases hd
      exact hctx fv' d (by
        show (m'.lctx.mkLetDecl _ _ _ _ _).find? fv' = _
        rw [LocalContext.find?_mkLetDecl hwf'.tr.1 hfr, if_neg (by simpa using hne)]
        exact hd)
    · dsimp only
      split
      · exact ⟨htv.1, htv.2, Expr.SuppIn.abstract1_bfree e 0 he⟩
      · exact Expr.SuppIn.lowerLooseBVars'_bfree _ 1 1 (Expr.SuppIn.abstract1_bfree e 0 he)

/-- Each binder domain along `e`'s spine of pis is allowed by `S`: what `isRec` checks of a
constructor's type. -/
def spineIn (S : Supp) : Expr → Prop
  | .forallE _ dom body _ => dom.SuppIn S ∧ spineIn S body
  | _ => True

theorem spineIn_instantiate1 {S : Supp} {x : FVarId} (hx : S.fv x) :
    ∀ {e : Expr} {d : Nat}, spineIn S e → spineIn S (e.instantiate1' (.fvar x) d)
  | .forallE .., _, h =>
    ⟨Expr.SuppIn.instantiate1 (a := .fvar x) hx h.1, spineIn_instantiate1 hx h.2⟩
  | .bvar i, d, _ => by
    simp only [Expr.instantiate1']
    split; · trivial
    split <;> simp [Expr.liftLooseBVars', spineIn]
  | .mdata .., _, _ | .proj .., _, _ | .app .., _, _ | .lam .., _, _ | .letE .., _, _
  | .const .., _, _ | .sort _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => by
    simp [Expr.instantiate1', spineIn]

theorem spineIn_inst1 {S : Supp} {x : FVarId} (hx : S.fv x) {e : Expr} (h : spineIn S e) :
    spineIn S (e.instantiate1 (.fvar x)) := by
  rw [Lean.Expr.instantiate1_eq]; exact spineIn_instantiate1 hx h

theorem spineIn_instantiateRev_fvars {B : Name → Prop} {xs : List FVarId} {e : Expr}
    (h : spineIn (BFree B) e) : spineIn (BFree B) (e.instantiateRev (xs.map .fvar).toArray) := by
  rw [Expr.instantiateRev_eq_instantiateList (by simp [Expr.looseBVarRange'])]
  have go : ∀ (as : List FVarId) (e : Expr), spineIn (BFree B) e →
      spineIn (BFree B) (e.instantiateList (as.map .fvar)) := by
    intro as
    induction as with
    | nil => intro _ h; exact h
    | cons a as ih => intro e h; exact ih _ (spineIn_instantiate1 trivial h)
  simpa [List.map_reverse] using go xs.reverse e h

/-- What a computation over `m` may mention, without the names `B`. -/
def Ext.suppB (m : TypeChecker.MLCtx) (B : Name → Prop) : Supp :=
  ⟨(· ∈ m.vlctx.fvars), fun _ => True, fun n => ¬B n⟩

theorem Ext.suppB_closed [VEnv.Injective] {m cb ρ} (H : Ext m cb ρ)
    (hcl : ConstMap.Closed cb.env.constants) {B : Name → Prop}
    (hctx : ∀ fv d, m.lctx.find? fv = some d →
      d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B))
    (henvB : ∀ n ci, cb.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m)
    (hprim : ∀ n, B n → Environment.primitives.contains n = false)
    (hdummy : ¬B `_inhabitedExprDummy) :
    (Ext.suppB m B).Closed cb.tc.toContext := by
  obtain ⟨hC, hE⟩ := H.suppClosed hcl
  have p (n) (h : Environment.primitives.contains n = true) : ¬B n := fun hb => by
    simp [hprim n hb] at h
  refine ⟨fun fv d hfv hd => ?_, ⟨fun n ci h hn => ?_, fun op hop _ => ?_, fun op hop _ => ?_,
    hdummy⟩⟩
  · obtain ⟨h1, h2⟩ := hC fv d hfv hd
    have e := H.lctx fv hfv
    change cb.lctx.find? fv = some d at hd
    rw [hd] at e
    obtain ⟨d', hd', he⟩ : ∃ d', m.lctx.find? fv = some d' ∧ d.erase = d'.erase := by
      cases h : m.lctx.find? fv <;> rw [h] at e <;> simp_all
    obtain ⟨e1, e2⟩ := LocalDecl.erase_type he
    obtain ⟨b1, b2⟩ := hctx fv d' hd'
    exact ⟨Expr.SuppIn.mono (S := ⟨(· ∈ m.vlctx.fvars), fun _ => True, fun n => True ∧ ¬B n⟩)
        (S' := Ext.suppB m B) ⟨fun _ => id, fun _ => id, fun _ h => h.2⟩ (Expr.SuppIn.inter h1 (e1 ▸ b1)),
      Expr.SuppIn.mono (S := ⟨(· ∈ m.vlctx.fvars), fun _ => True, fun n => True ∧ ¬B n⟩)
        (S' := Ext.suppB m B) ⟨fun _ => id, fun _ => id, fun _ h => h.2⟩ (Expr.SuppIn.inter h2 (e2 ▸ b2))⟩
  · exact henvB n ci h hn
  · refine ⟨p _ ?_, p _ ?_, p _ ?_⟩ <;>
      simp +decide [Environment.primitives, NameSet.ofList, NameSet.contains]
  · refine ⟨p _ ?_, p _ ?_⟩ <;>
      simp +decide [Environment.primitives, NameSet.ofList, NameSet.contains]

/-- `whnf` of an expression free of the names `B`, in a context whose declarations are too, is
free of them. -/
theorem Ext.whnfB [VEnv.Injective] {m cb ρ} (H : Ext m cb ρ)
    (hcl : ConstMap.Closed cb.env.constants) {B : Name → Prop}
    (hclB : (Ext.suppB m B).Closed cb.tc.toContext) {e : Expr} {E : VExpr}
    (he : (cb.small m H.wf).TrExprS e E) (hB : e.SuppIn (BFree B)) :
    WF cb (monadLift (TypeChecker.whnf e) : M Expr) fun e₁ =>
      e₁.SuppIn (BFree B) ∧ (cb.small m H.wf).FVarsBelow e e₁ ∧ (cb.small m H.wf).TrExpr e₁ E := by
  have hs : ∀ fv ∈ e.fvarsList, fv ∈ m.vlctx.fvars := (fvarsIn_iff.1 he.fvarsIn).1
  have heS : e.SuppIn (Ext.suppB m B) :=
    Expr.SuppIn.mono (S := ⟨(· ∈ m.vlctx.fvars), fun _ => True, fun n => True ∧ ¬B n⟩)
      (S' := Ext.suppB m B) ⟨fun _ => id, fun _ => id, fun _ h => h.2⟩
      (Expr.SuppIn.inter (Ext.suppIn_iff.2 hs) hB)
  refine (WF.liftTC_sim hcl (VContext.suppState hcl) (TypeChecker.RecM.SS.run
    (fun _ hm => (hm.whnf (S := Ext.suppB m B)
      (H.agree.mono ⟨fun _ => id, fun _ => id, fun _ _ => trivial⟩)
      hclB (H.tdom hs) heS).mono fun a _ _ hQ => hQ _ hclB heS) rfl)
    (fun _ => H.freshFor) rfl (TypeChecker.whnf.WF he)).mono fun e₁ h =>
      ⟨Expr.SuppIn.mono (S := Ext.suppB m B) (S' := BFree B)
        ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ => id⟩ h.1, h.2⟩

theorem _root_.Lean.Expr.instantiateRev_forallE {name dom body bi} {as : Array Expr}
    (h : ∀ a ∈ as, a.looseBVarRange' = 0) :
    (Expr.forallE name dom body bi).instantiateRev as =
      .forallE name (dom.instantiateRev as) (body.instantiateList as.toList.reverse 1) bi := by
  rw [Expr.instantiateRev_eq_instantiateList h, Expr.instantiateRev_eq_instantiateList h,
    Expr.instantiateList_forallE]

theorem _root_.Lean.Expr.instantiateRev_push_body {body x : Expr} {as : Array Expr}
    (has : ∀ a ∈ as, a.looseBVarRange' = 0) (hx : x.looseBVarRange' = 0) :
    (body.instantiateList as.toList.reverse 1).instantiate1 x =
      body.instantiateRev (as.push x) := by
  rw [Lean.Expr.instantiate1_eq, Expr.instantiateList_instantiate1_comm hx,
    Expr.instantiateRev_push hx, Expr.instantiateRev_eq_instantiateList has]

theorem _root_.Lean.Expr.instantiateRev_not_forallE {t : Expr} {xs : List FVarId}
    (ht : ∀ name dom body bi, t ≠ .forallE name dom body bi) :
    ∀ name dom body bi, t.instantiateRev (xs.map .fvar).toArray ≠ .forallE name dom body bi := by
  rw [Expr.instantiateRev_eq_instantiateList (by simp [Expr.looseBVarRange'])]
  have go : ∀ (as : List FVarId) (e : Expr) (k : Nat),
      (∀ name dom body bi, e ≠ .forallE name dom body bi) →
      ∀ name dom body bi, e.instantiateList (as.map .fvar) k ≠ .forallE name dom body bi := by
    intro as
    induction as with
    | nil => intro _ _ h; exact h
    | cons a as ih =>
      intro e k he
      refine ih _ k ?_
      cases e with
      | bvar _ =>
        simp only [Expr.instantiate1']
        split
        · intro _ _ _ _ h; cases h
        · split <;> intro _ _ _ _ h <;> cases h
      | forallE => exact (he _ _ _ _ rfl).elim
      | _ => intro _ _ _ _ h; cases h
  simpa [List.map_reverse] using go xs.reverse t 0 ht

theorem _root_.Lean.Expr.domStrips_instantiateRev_fvars {t : Expr} {xs : List FVarId} :
    (t.instantiateRev (xs.map .fvar).toArray).domStrips = t.domStrips := by
  rw [Expr.instantiateRev_eq_instantiateList (by simp [Expr.looseBVarRange'])]
  have go : ∀ (as : List FVarId) (e : Expr) (k : Nat),
      (e.instantiateList (as.map .fvar) k).domStrips = e.domStrips := by
    intro as
    induction as with
    | nil => intro _ _; rfl
    | cons a as ih => intro e k; simp [Expr.instantiateList, ih, Lean.Expr.domStrips_instantiate1']
  simpa [List.map_reverse] using go xs.reverse t 0

theorem declareConstructors.arity_succ : ∀ (i : Nat) (e : Expr),
    declareConstructors.arity (i + 1) e = declareConstructors.arity i e + 1
  | i, .forallE _ _ b _ => by
    simp only [declareConstructors.arity]; exact arity_succ (i + 1) b
  | _, .bvar _ | _, .fvar _ | _, .mvar _ | _, .sort _ | _, .const .. | _, .app .. | _, .lam ..
  | _, .letE .. | _, .lit _ | _, .mdata .. | _, .proj .. => by simp [declareConstructors.arity]

theorem declareConstructors.le_arity : ∀ (i : Nat) (e : Expr), i ≤ declareConstructors.arity i e
  | i, .forallE _ _ b _ => by
    simp only [declareConstructors.arity]; have := le_arity (i + 1) b; omega
  | _, .bvar _ | _, .fvar _ | _, .mvar _ | _, .sort _ | _, .const .. | _, .app .. | _, .lam ..
  | _, .letE .. | _, .lit _ | _, .mdata .. | _, .proj .. => by simp [declareConstructors.arity]

theorem declareConstructors.arity_instantiate1' {x : FVarId} : ∀ (e : Expr) (i d : Nat),
    declareConstructors.arity i (e.instantiate1' (.fvar x) d) = declareConstructors.arity i e
  | .forallE _ _ b _, i, d => by
    simp only [Expr.instantiate1', declareConstructors.arity]
    exact arity_instantiate1' b (i + 1) (d + 1)
  | .bvar j, i, d => by
    simp only [Expr.instantiate1']
    split <;> [rfl; split] <;> simp [declareConstructors.arity, Expr.liftLooseBVars']
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const .., _, _ | .app .., _, _
  | .lam .., _, _ | .letE .., _, _ | .lit _, _, _ | .mdata .., _, _ | .proj .., _, _ => by
    simp [Expr.instantiate1', declareConstructors.arity]

theorem _root_.Lean4Lean.VEnv.IsType.foralls_defeq [VEnv.Injective] {env : VEnv} {U : Nat}
    (henv : env.WF) : ∀ {Γ : List VExpr} {As Bs : List VExpr} {R : VExpr},
    OnCtx Γ (env.IsType U) → env.TeleDefEq U Γ As Bs →
    env.IsType U Γ (.foralls As R) → env.IsType U Γ (.foralls Bs R)
  | _, [], [], _, _, .nil, h => h
  | Γ, A :: As, B :: Bs, R, hΓ, .cons hAB htele, h => by
    obtain ⟨hAT, hBT⟩ := h.forallE_inv henv.ordered
    obtain ⟨u, hAS⟩ := hAT
    have hAB' := hAB.of_l henv hΓ hAS
    have hBT' : env.IsType U (B :: Γ) (.foralls As R) := by
      obtain ⟨v, hS⟩ := hBT
      exact ⟨v, hS.defeqDFC henv.ordered (.succ (.refl hΓ) hAB')⟩
    have hΓB : OnCtx (B :: Γ) (env.IsType U) := ⟨hΓ, u, hAB'.hasType.2⟩
    have hBs := foralls_defeq henv hΓB htele hBT'
    exact .forallE ⟨u, hAB'.hasType.2⟩ hBs

theorem declareConstructors.arity_instantiateRev_fvars {t : Expr} {xs : List FVarId} {i : Nat} :
    declareConstructors.arity i (t.instantiateRev (xs.map .fvar).toArray) =
      declareConstructors.arity i t := by
  rw [Expr.instantiateRev_eq_instantiateList (by simp [Expr.looseBVarRange'])]
  have go : ∀ (as : List FVarId) (e : Expr) (k : Nat),
      declareConstructors.arity i (e.instantiateList (as.map .fvar) k) =
        declareConstructors.arity i e := by
    intro as
    induction as with
    | nil => intro _ _; rfl
    | cons a as ih =>
      intro e k
      simp only [List.map_cons, Expr.instantiateList]
      rw [ih, declareConstructors.arity_instantiate1']
  simpa [List.map_reverse] using go xs.reverse t 0

/-- `t` with head annotations stripped from every binder domain along its pi spine. -/
def _root_.Lean.Expr.consumeFieldAnnotations' : Expr → Expr
  | .forallE name dom body bi =>
    .forallE name dom.consumeTypeAnnotations' body.consumeFieldAnnotations' bi
  | t => t

theorem _root_.Lean.Expr.arity_consumeFieldAnnotations' : ∀ (e : Expr) (i : Nat),
    declareConstructors.arity i e.consumeFieldAnnotations' = declareConstructors.arity i e
  | .forallE _ _ b _, i => arity_consumeFieldAnnotations' b (i + 1)
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .app .., _ | .lam .., _
  | .letE .., _ | .lit _, _ | .mdata .., _ | .proj .., _ => rfl

/-- A telescope context is its top variables over the rest. -/
theorem _root_.Lean4Lean.TypeChecker.MLCtx.IsTele.vlctx_split : ∀ (n : Nat)
    {m : TypeChecker.MLCtx} {fvs₁ fvs₂ : List FVarId} {tys₁ tys₂ : List VExpr},
    fvs₂.length = n → m.IsTele (fvs₁ ++ fvs₂) (tys₁ ++ tys₂) → fvs₂.length = tys₂.length →
    ∀ hk, ∃ Δtop : VLCtx, m.vlctx = Δtop ++ (m.dropN n hk).vlctx ∧ Δtop.length = n ∧
      (∀ x ∈ Δtop, x.1.isSome ∧ ∃ A, x.2 = .vlam A) ∧ (m.dropN n hk).IsTele fvs₁ tys₁
  | 0, m, fvs₁, fvs₂, tys₁, tys₂, hn, h, hlen, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨[], rfl, rfl, nofun, by simpa using h⟩
  | n + 1, m, fvs₁, fvs₂, tys₁, tys₂, hn, h, hlen, hk => by
    obtain ⟨tys₂, ty, rfl⟩ : ∃ a b, tys₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat tys₂).resolve_left (by rintro rfl; simp_all)
    obtain ⟨fvs₂, fv, rfl⟩ : ∃ a b, fvs₂ = a ++ [b] :=
      by simpa using (List.eq_nil_or_concat fvs₂).resolve_left (by rintro rfl; simp at hn)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen hn
    rw [← List.append_assoc, ← List.append_assoc] at h
    obtain ⟨name, ty', bi, m', rfl, h'⟩ := h.snoc_inv
    obtain ⟨Δtop, e, hl, hv, ht⟩ := vlctx_split n hn h' hlen
      (by simp [TypeChecker.MLCtx.length] at hk; omega)
    refine ⟨(some (fv, ty'.fvarsList), .vlam ty) :: Δtop, ?_, by simp [hl], ?_, ht⟩
    · simp only [TypeChecker.MLCtx.vlctx, TypeChecker.MLCtx.dropN]; rw [e]; rfl
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨rfl, _, rfl⟩
      · exact hv x hx

theorem _root_.Lean4Lean.VLCtx.IsDefEq.isUniqueCtx {env : VEnv} {U : Nat} :
    ∀ {Δ₁ Δ₂ : VLCtx}, VLCtx.IsDefEq env U Δ₁ Δ₂ → (∀ x ∈ Δ₂, ∃ A, x.2 = .vlam A) →
      TrExprS.IsUniqueCtx Δ₁ Δ₂
  | _, _, .nil, _ => .base
  | _, _, .cons H _ hd, hl => by
    obtain ⟨A, hA⟩ := hl _ (.head _)
    cases hd with
    | vlam => exact .cons (H.isUniqueCtx fun x hx => hl x (.tail _ hx)) .vlam
    | vlet => cases hA

theorem stripAnnotations.WF_heads [VEnv.Injective] {env : Environment} {venv : VEnv}
    {safety : DefinitionSafety} (hE : TrEnv safety env venv) (henv : venv.WF) {e : Expr} :
    (stripAnnotations env e).WF fun e' =>
      e' = e.consumeTypeAnnotations' ∧ venv.StripOK e ∧
        e.StripHeads fun n => (∃ v, env.find? n = some (.defnInfo v)) ∧ venv.AnnotDef n := by
  intro r h
  obtain ⟨h1, h2⟩ := stripAnnotations.WF hE henv r h
  exact ⟨h1, h2, Lean.Expr.StripHeads.and (stripAnnotations_heads h) (stripAnnotations_rules hE h)⟩

/-- `consumeFieldAnnotations` strips head annotations from every field domain and checks each
annotation in the environment. -/
theorem consumeFieldAnnotations.WF [VEnv.Injective] {env : Environment} {venv : VEnv}
    {safety : DefinitionSafety} (hE : TrEnv safety env venv) (henv : venv.WF) :
    ∀ (e : Expr), (consumeFieldAnnotations env e).WF fun e' =>
      e' = e.consumeFieldAnnotations' ∧
      ∀ (Us : List Name) (Δ : VLCtx) (Ds : List VExpr) (R : VExpr),
        Δ.WF venv Us.length →
        (∀ x ∈ Δ, ∃ A, x.2 = .vlam A) →
        declareConstructors.arity 0 e = Ds.length →
        TrExprS venv Us Δ e (.foralls Ds R) →
        ∃ Vs, Vs.length = Ds.length ∧
          TrExprS venv Us Δ e' (.foralls Vs R) ∧
          ∀ k D V, Ds[k]? = some D → Vs[k]? = some V →
            venv.IsDefEqU Us.length ((Vs.take k).reverse ++ Δ.toCtx) D V ∧
            D.StripsToBy (fun n => (∃ v, env.find? n = some (.defnInfo v)) ∧ venv.AnnotDef n) V ∧
            V = D.stripN (e.domStrips[k]?.getD 0) := by
  intro e
  induction e with
  | forallE name dom body bi _ ihb =>
    unfold consumeFieldAnnotations
    refine Except.WF.bind (stripAnnotations.WF_heads hE henv) fun dom' ⟨hdeq, hok, hheads⟩ => ?_
    subst hdeq
    refine Except.WF.bind ihb fun body' ⟨hbeq, hbody⟩ => ?_
    subst hbeq
    refine Except.WF.pure ⟨rfl, fun Us Δ Ds R hΔ hvl har htr => ?_⟩
    cases Ds with
    | nil =>
      simp only [declareConstructors.arity, declareConstructors.arity_succ, List.length_nil] at har
      omega
    | cons D Ds =>
      simp only [VExpr.foralls_cons] at htr
      cases htr with | forallE hDT hBT hD hB =>
      obtain ⟨V, hV, hdef, hwithin⟩ := TrExprS.consumeTypeAnnotations' henv hΔ hok hD hheads
      have hVeq : V = D.stripN dom.annStrips :=
        hV.unique (TrExprS.IsUnique.all _) hD.consumeTypeAnnotations'_stripN
      obtain ⟨u, hDS⟩ := hDT
      have hDV := hdef.of_l henv hΔ.toCtx hDS
      have hVT : venv.IsType Us.length Δ.toCtx V := ⟨u, hDV.hasType.2⟩
      have hΔeq : VLCtx.IsDefEq venv Us.length ((none, .vlam D) :: Δ) ((none, .vlam V) :: Δ) :=
        .cons (.refl henv.ordered hΔ) nofun (.vlam hDV)
      have hvl' : ∀ x ∈ ((none, .vlam V) :: Δ : VLCtx), ∃ A, x.2 = .vlam A := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, rfl⟩
        · exact hvl x hx
      obtain ⟨B', hB'⟩ := hB.defeqDFC henv hΔeq
      have hB'eq : B' = .foralls Ds R :=
        (hB.unique' (hΔeq.isUniqueCtx hvl') (TrExprS.IsUnique.all _) hB').symm
      subst hB'eq
      have har' : declareConstructors.arity 0 body = Ds.length := by
        simp only [declareConstructors.arity, declareConstructors.arity_succ, List.length_cons] at har
        omega
      obtain ⟨Vs, hVsl, hBtr, hVsp⟩ := hbody Us ((none, .vlam V) :: Δ) Ds R ⟨hΔ, nofun, hVT⟩
        hvl' har' hB'
      have hBtrT : venv.IsType Us.length (V :: Δ.toCtx) (.foralls Vs R) := by
        obtain ⟨v, hBS⟩ := hBT
        have h1 := (hB.uniq henv hΔeq hB').defeqDFC henv.ordered hΔeq.defeqCtx
        have h2 : venv.HasType Us.length (V :: Δ.toCtx) (.foralls Ds R) (.sort v) :=
          (hBS.defeqDFC henv.ordered hΔeq.defeqCtx).defeqU_l henv ⟨hΔ.toCtx, hVT⟩ h1
        have htele : venv.TeleDefEq Us.length (V :: Δ.toCtx) Ds Vs := by
          clear h1 h2
          have go : ∀ (As Bs : List VExpr) (Γ : List VExpr),
              As.length = Bs.length →
              (∀ k A B, As[k]? = some A → Bs[k]? = some B →
                venv.IsDefEqU Us.length ((Bs.take k).reverse ++ Γ) A B) →
              venv.TeleDefEq Us.length Γ As Bs := by
            intro As
            induction As with
            | nil => intro Bs _ h _; obtain rfl := List.eq_nil_of_length_eq_zero h.symm; exact .nil
            | cons A As ih =>
              intro Bs Γ hl h
              cases Bs with
              | nil => simp at hl
              | cons B Bs =>
                refine .cons (by simpa using h 0 A B rfl rfl) (ih Bs (B :: Γ) (by simpa using hl)
                  fun k A' B' h1 h2 => by simpa using h (k + 1) A' B' h1 h2)
          exact go Ds Vs (V :: Δ.toCtx) hVsl.symm fun k D' V' h1 h2 => (hVsp k D' V' h1 h2).1
        exact VEnv.IsType.foralls_defeq henv ⟨hΔ.toCtx, hVT⟩ htele ⟨v, h2⟩
      refine ⟨V :: Vs, by simp [hVsl], .forallE hVT hBtrT hV hBtr, fun k D' V' h1 h2 => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2
        exact ⟨by simpa using hdef, hwithin, by simpa [Lean.Expr.domStrips] using hVeq⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at h1 h2
        have := hVsp k D' V' h1 h2
        simpa [Lean.Expr.domStrips, VLCtx.toCtx] using this
  | _ =>
    unfold consumeFieldAnnotations
    refine Except.WF.pure ⟨rfl, fun Us Δ Ds R _ _ har htr => ?_⟩
    simp only [declareConstructors.arity] at har
    obtain rfl : Ds = [] := List.eq_nil_of_length_eq_zero har.symm
    exact ⟨[], rfl, htr, fun _ _ _ h => by simp at h⟩

/-- `deepWhnfField`'s loop: reduces the spine and normalizes codomains under local binders,
returning a closed `forallE`-telescope over `mk₀` definitionally equal to `Π xtys, T`. -/
theorem deepWhnfField.loop.WF [VEnv.Injective] {c₀ : VContext} :
    ∀ fuel (fvs : List FVarId) (t : Expr) (c : VContext) (mk₀ mk : MLCtx) (ρ : Lift)
      (baseFvs : List FVarId) (baseTys xtys : List VExpr) (T : VExpr)
      (B : Name → Prop) (ZB : Prop),
      c.venv.WF → ConstMap.Closed c.env.constants →
      Ext mk c ρ →
      mk.IsTele (baseFvs ++ fvs) (baseTys ++ xtys) →
      fvs.length = xtys.length →
      (∃ hk, mk.dropN fvs.length hk = mk₀) →
      TrExprS c.venv c.lparams mk.vlctx t T →
      c.venv.IsType c.lparams.length mk.vlctx.toCtx T →
      (ZB → t.SuppIn (BFree B) ∧
        (∀ fv d, mk.lctx.find? fv = some d →
          d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) ∧
        (∀ n ci, c.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m) ∧
        (∀ n, B n → Environment.primitives.contains n = false) ∧
        ¬B `_inhabitedExprDummy) →
      WF c (deepWhnfField.loop (fvs.map .fvar).toArray t fuel) fun ndom =>
        ∃ N', TrExprS c.venv c.lparams mk₀.vlctx ndom N' ∧
          c.venv.IsDefEqU c.lparams.length mk₀.vlctx.toCtx (.foralls xtys T) N' ∧
          (ZB → ndom.SuppIn (BFree B)) ∧
          (fvs = [] → ∀ n us ax, t = .const n us → c.env.find? n = some (.axiomInfo ax) →
            ndom = .const n us) := by
  intro fuel
  induction fuel with
  | zero => intros; rw [deepWhnfField.loop]; exact .throw
  | succ fuel ih =>
  intro fvs t c mk₀ mk ρ baseFvs baseTys xtys T B ZB henv hcl X htele hlen ⟨hk, hdrop⟩ hT hTis hZB
  rw [deepWhnfField.loop]
  have hTm : (c.small mk X.wf).TrExprS t T := hT
  have hwhnf : AddInductive.WF c (monadLift (TypeChecker.whnf t) : M Expr) fun e₁ =>
      (ZB → e₁.SuppIn (BFree B)) ∧ (c.small mk X.wf).TrExpr e₁ T ∧
      (fvs = [] → ∀ n us ax, t = .const n us → c.env.find? n = some (.axiomInfo ax) →
        e₁ = .const n us) := by
    refine WF.and ?_ (WF.and (WF.mono (X.whnf hcl hTm) fun _ h => h.2) ?_)
    · by_cases hzb : ZB
      · obtain ⟨htB, hctxB, henvB, hprimB, hdummyB⟩ := hZB hzb
        have hclB := X.suppB_closed hcl hctxB henvB hprimB hdummyB
        exact (X.whnfB hcl hclB hTm htB).mono fun _ h _ => h.1
      · exact fun _ _ h => absurd h hzb
    · by_cases hax : fvs = [] ∧ ∃ n us ax, t = .const n us ∧ c.env.find? n = some (.axiomInfo ax)
      · obtain ⟨rfl, n, us, ax, rfl, hfind⟩ := hax
        exact (whnf_const_axiom.WF hfind).mono fun e₁ he _ _ _ _ ht' _ => by cases ht'; exact he
      · exact fun _ _ hf n us ax ht' hfind => absurd ⟨hf, n, us, ax, ht', hfind⟩ hax
  refine WF.bind hwhnf fun t₁ ⟨hB₁, htr₁, hax₁⟩ => ?_
  obtain ⟨T₁, hS₁, hT₁⟩ : TrExpr c.venv c.lparams mk.vlctx t₁ T := htr₁
  have hΔ := X.wf.tr.wf
  have hΓ := hΔ.toCtx
  have hT₁is : c.venv.IsType c.lparams.length mk.vlctx.toCtx T₁ := hTis.defeqU_l henv hΓ hT₁.symm
  cases t₁ with
  | forallE name dom body bi =>
    cases hS₁ with | forallE hdomT hbodyT hdom hbody =>
    rename_i dom' body'
    dsimp only
    refine WF.bind consumeTypeAnnotations.WF fun _ ⟨hx, hok⟩ => ?_; subst hx
    obtain ⟨tys, hty, hdefty, -⟩ := TrExprS.consumeTypeAnnotations' henv hΔ hok hdom
      (Lean.Expr.StripHeads.true _)
    have htyT : c.venv.IsType c.lparams.length mk.vlctx.toCtx tys := hdomT.defeqU_l henv hΓ hdefty
    obtain ⟨u, hdomS⟩ := hdomT
    have hdomty := hdefty.of_l henv hΓ hdomS
    have hΔeq : VLCtx.IsDefEq c.venv c.lparams.length
        ((none, .vlam dom') :: mk.vlctx) ((none, .vlam tys) :: mk.vlctx) :=
      .cons (.refl henv.ordered hΔ) nofun (.vlam hdomty)
    obtain ⟨body'', hbody''⟩ := hbody.defeqDFC henv hΔeq
    have hbodyeq := hbody.uniq henv hΔeq hbody''
    have hbodyT' : c.venv.IsType c.lparams.length (tys :: mk.vlctx.toCtx) body'' := by
      obtain ⟨v, hbodyS⟩ := hbodyT
      have h1 := hbodyeq.of_l henv (show OnCtx (dom' :: mk.vlctx.toCtx) _ from ⟨hΓ, _, hdomS⟩) hbodyS
      have h2 := h1.defeqDFC henv.ordered (.succ (.refl hΓ) hdomty)
      exact ⟨v, h2.hasType.2⟩
    refine WF.withLocalDecl (X.trExprS hty) (X.isType htyT) ?_
    have X' := X.push (name := name) (bi := bi) hty htyT
    have hinst : TrExprS c.venv c.lparams
        (MLCtx.vlam ⟨c.ngen.curr⟩ name dom.consumeTypeAnnotations' tys bi mk).vlctx
        (body.instantiate1 (.fvar ⟨c.ngen.curr⟩)) body'' := by
      rw [Lean.Expr.instantiate1_eq]; exact hbody''.inst_fvar henv.ordered X'.wf.tr.wf
    have harr : (List.map Expr.fvar fvs).toArray.push (.fvar ⟨c.ngen.curr⟩) =
        (List.map Expr.fvar (fvs ++ [FVarId.mk c.ngen.curr])).toArray := by simp
    rw [harr]
    have htele' : (MLCtx.vlam ⟨c.ngen.curr⟩ name dom.consumeTypeAnnotations' tys bi mk).IsTele
        (baseFvs ++ (fvs ++ [FVarId.mk c.ngen.curr])) (baseTys ++ (xtys ++ [tys])) := by
      simpa [List.append_assoc] using htele.vlam
    have hdrop' : ∃ hk', (MLCtx.vlam ⟨c.ngen.curr⟩ name dom.consumeTypeAnnotations' tys bi mk).dropN
        (fvs ++ [FVarId.mk c.ngen.curr]).length hk' = mk₀ := by
      refine ⟨by simp [MLCtx.length]; omega, ?_⟩
      rw [MLCtx.dropN_congr (show (fvs ++ [FVarId.mk c.ngen.curr]).length = fvs.length + 1 by simp)
        _ (by simp [MLCtx.length]; omega)]
      exact hdrop
    have hZB' : ZB → (body.instantiate1 (.fvar ⟨c.ngen.curr⟩)).SuppIn (BFree B) ∧
        (∀ fv d, (MLCtx.vlam ⟨c.ngen.curr⟩ name dom.consumeTypeAnnotations' tys bi mk).lctx.find? fv =
          some d → d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) ∧
        (∀ n ci, c.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m) ∧
        (∀ n, B n → Environment.primitives.contains n = false) ∧
        ¬B `_inhabitedExprDummy := by
      intro hzb
      obtain ⟨-, hctxB, henvB, hprimB, hdummyB⟩ := hZB hzb
      obtain ⟨hdomB, hbodyB⟩ := hB₁ hzb
      refine ⟨by rw [Lean.Expr.instantiate1_eq]; exact Expr.SuppIn.instantiate1 (S := BFree B) (a := .fvar _) trivial hbodyB,
        fun fv d hd => ?_, henvB, hprimB, hdummyB⟩
      change (mk.lctx.mkLocalDecl _ name dom.consumeTypeAnnotations' bi).find? fv = some d at hd
      rw [LocalContext.find?_mkLocalDecl X.wf.tr.1 X'.wf.2.1] at hd
      split at hd
      · cases hd; exact ⟨hdomB.consumeTypeAnnotations', trivial⟩
      · exact hctxB fv d hd
    refine (ih (fvs ++ [FVarId.mk c.ngen.curr]) _
      (c.push name dom.consumeTypeAnnotations' (tys.lift' ρ) bi (X.trExprS hty) (X.isType htyT))
      mk₀ _ _ baseFvs baseTys (xtys ++ [tys]) body'' B ZB
      henv hcl X' htele' (by simp [hlen]) hdrop' hinst hbodyT' hZB').mono fun ndom h => ?_
    obtain ⟨N', hN', hdef', hNB, -⟩ := h
    refine ⟨N', hN', ?_, hNB, fun hf n us ax ht' hfind => by
      have := hax₁ hf n us ax ht' hfind; cases this⟩
    obtain ⟨v, hbodyS⟩ := hbodyT
    have hfe : c.venv.IsDefEq c.lparams.length mk.vlctx.toCtx (.forallE dom' body') (.forallE tys body'')
        (.sort (.imax u v)) :=
      .forallEDF hdomty (hbodyeq.of_l henv (show OnCtx (dom' :: mk.vlctx.toCtx) _ from ⟨hΓ, _, hdomS⟩) hbodyS)
    have hTbody : c.venv.IsDefEqU c.lparams.length mk.vlctx.toCtx T (.forallE tys body'') :=
      hT₁.symm.trans henv hΓ ⟨_, hfe⟩
    obtain ⟨uT, hTS⟩ := hTis
    have hTbody' := hTbody.of_l henv hΓ hTS
    have hxtysT : c.venv.IsTele c.lparams.length mk₀.vlctx.toCtx xtys := by
      have hfull := htele.isTele X.wf
      have hbase := htele.dropN (As := baseTys) (Bs := xtys)
      obtain ⟨hk₁, hbaseT⟩ := hbase
      have hm₀ : mk₀ = mk.dropN xtys.length hk₁ := by
        rw [← hdrop]; exact MLCtx.dropN_congr hlen _ _
      rw [hm₀, hbaseT.toCtx]
      simpa using (VEnv.IsTele.append_inv hfull).2
    have hctxEq : mk.vlctx.toCtx = xtys.reverse ++ mk₀.vlctx.toCtx := by
      have := htele.toCtx
      obtain ⟨hk₁, hbaseT⟩ := htele.dropN (As := baseTys) (Bs := xtys)
      have hm₀ : mk₀ = mk.dropN xtys.length hk₁ := by
        rw [← hdrop]; exact MLCtx.dropN_congr hlen _ _
      rw [hm₀, hbaseT.toCtx]; simpa [List.reverse_append] using this
    rw [hctxEq] at hTbody'
    obtain ⟨_, hfc⟩ := VEnv.IsDefEq.foralls_congr hxtysT hTbody'
    rw [VExpr.foralls_append, VExpr.foralls_cons, VExpr.foralls_nil] at hdef'
    have hΓ₀ : OnCtx mk₀.vlctx.toCtx (c.venv.IsType c.lparams.length) := by
      rw [← hdrop]; exact (X.wf.dropN fvs.length hk).tr.wf.toCtx
    exact VEnv.IsDefEqU.trans henv hΓ₀ ⟨_, hfc⟩ hdef'
  | _ =>
    dsimp only
    refine WF.bind (Q := (· = c.lctx)) (fun _ h => by cases h; rfl) fun lctx hl => ?_
    subst hl
    have hag : ∀ x ∈ fvs, (c.lctx.find? x).map LocalDecl.erase =
        (mk.lctx.find? x).map LocalDecl.erase := fun x hx =>
      X.lctx x (by rw [htele.fvars]; simp [hx])
    obtain ⟨hk', heq, htrM, -⟩ := mkForall_tele (lctx := c.lctx) henv X.wf htele hlen hag hS₁ hT₁is
    have hd : mk.dropN fvs.length hk' = mk₀ := hdrop
    rw [hd] at htrM
    refine WF.pure ⟨.foralls xtys T₁, by rw [heq]; exact htrM, ?_, ?_, ?_⟩
    · have hxtysT : c.venv.IsTele c.lparams.length mk₀.vlctx.toCtx xtys := by
        have hfull := htele.isTele X.wf
        obtain ⟨hk₁, hbaseT⟩ := htele.dropN (As := baseTys) (Bs := xtys)
        have hm₀ : mk₀ = mk.dropN xtys.length hk₁ := by
          rw [← hdrop]; exact MLCtx.dropN_congr hlen _ _
        rw [hm₀, hbaseT.toCtx]
        simpa using (VEnv.IsTele.append_inv hfull).2
      have hctxEq : mk.vlctx.toCtx = xtys.reverse ++ mk₀.vlctx.toCtx := by
        have := htele.toCtx
        obtain ⟨hk₁, hbaseT⟩ := htele.dropN (As := baseTys) (Bs := xtys)
        have hm₀ : mk₀ = mk.dropN xtys.length hk₁ := by
          rw [← hdrop]; exact MLCtx.dropN_congr hlen _ _
        rw [hm₀, hbaseT.toCtx]; simpa [List.reverse_append] using this
      obtain ⟨uT, hTS⟩ := hTis
      have hTT₁ := hT₁.symm.of_l henv hΓ hTS
      rw [hctxEq] at hTT₁
      obtain ⟨_, hfc⟩ := VEnv.IsDefEq.foralls_congr hxtysT hTT₁
      exact ⟨_, hfc⟩
    · intro hzb
      rw [heq]
      obtain ⟨-, hctxB, -, -, -⟩ := hZB hzb
      exact MLCtx.mkForall_suppIn_bfree fvs.length hk' X.wf hctxB (hB₁ hzb)
    · intro hf n us ax ht' hfind
      subst hf
      have he1 := hax₁ rfl n us ax ht' hfind
      rw [he1]
      exact LocalContext.mkBinding_eq (isLambda := false) (lctx := c.lctx) (xs := []) (b := .const n us)

theorem checkPositivity.WF_atom [VEnv.Injective] {venv₀ : VEnv} {types : List InductiveType}
    {Us : List Name} (hUs : Us.Nodup) {stats : InductiveStats} {Mp : MLCtx} {pfvs : List FVarId}
    {params : List VExpr} (hMp : Mp.IsTele pfvs params)
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = Us.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {params' : List VExpr} {level : VLevel} {isUnsafe : Bool} {ctor : Name} {idx : Nat}
    {venv : VEnv} (hB : BlockFresh venv₀ venv types) {e : Expr}
    (hne : ∀ name dom body bi, e ≠ .forallE name dom body bi) (Δtop : VLCtx) (T : VExpr)
    (hΔs : (Δtop ++ Mp.vlctx).WF venv Us.length)
    (htop : ∀ x ∈ Δtop, ∃ A, x.2 = .vlam A)
    (hT : TrExprS venv Us (Δtop ++ Mp.vlctx) e T) :
    (checkPositivity stats ctor idx e).WF fun _ =>
      ∀ d, Compat Us params' level isUnsafe types stats.nindices d →
        d.params.length = params.length →
        d.Positive venv (Δtop ++ Mp.vlctx).toCtx Δtop.length T := by
  have hvl : ∀ x ∈ Δtop ++ Mp.vlctx, ∃ A, x.2 = .vlam A := by
    intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact htop x hx
    · exact (hMp.vlam_entries x hx).2
  have hcp : checkPositivity stats ctor idx e =
      if hasIndOcc stats.indConsts e && (isValidIndApp? stats e).isNone then
        throw <| .other s!"arg #{idx + 1} of '{ctor}' \
          has a non valid occurrence of the datatypes being declared"
      else pure () := by
    cases e with
    | forallE name dom body bi => exact (hne name dom body bi rfl).elim
    | _ => unfold checkPositivity; rfl
  rw [hcp]
  split
  · exact fun _ h => nomatch h
  · rename_i hok
    simp only [Bool.and_eq_true, not_and] at hok
    refine Except.WF.pure fun d hd hdp => ?_
    by_cases hocc : hasIndOcc stats.indConsts e = true
    · have hsome := hok hocc
      rw [Option.isNone_iff_eq_none] at hsome
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hsome
      obtain ⟨hjs, hval⟩ := isValidIndApp?_some hj
      have hjt : j < types.length := by
        rw [← Array.length_toList, hind, List.length_map] at hjs; exact hjs
      obtain ⟨Tj, is, hTj, hlen, hE, hall⟩ := validIndApp_tr hUs hpar hlev hind
        (ParamsAt.tele_vlam hMp hΔs.fvwf htop) hval hjt hT hd
        (hdp.trans hMp.length_eq.symm) fun a a' ha hno => by
          rw [hd.names]; exact hB.not_mentions hind hΔs hvl ha hno
      refine .app (by rw [List.getOpt_eq_getElem?]; exact VInductDecl.allTypes_getElem?_of_types hTj) hlen ?_ hall
      rw [VInductiveType.typeApp_of_none (hd.nested Tj (List.mem_of_getElem? hTj))]
      rw [hdp, ← hMp.length_eq] at hE ⊢
      rw [← hE, hd.uvars]
      exact TrExprS.wf hB.wf.ordered hΔs hT
    · simp only [Bool.not_eq_true] at hocc
      refine .none (A := T) ?_ ?_
      · rw [hd.uvars]; exact TrExprS.wf hB.wf.ordered hΔs hT
      · rw [hd.names]; simpa using hB.not_mentions hind hΔs hvl hT hocc

/-- Pure `checkPositivity` on a `deepWhnfField` normal form `e` translating to `T` under `Δtop ++ Mp`. -/
theorem checkPositivity.WF [VEnv.Injective] {venv₀ : VEnv} {types : List InductiveType} {Us : List Name}
    (hUs : Us.Nodup) {stats : InductiveStats} {Mp : MLCtx} {pfvs : List FVarId}
    {params : List VExpr} (hMp : Mp.IsTele pfvs params)
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = Us.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {params' : List VExpr} {level : VLevel} {isUnsafe : Bool} {ctor : Name} {idx : Nat}
    {venv : VEnv} (hB : BlockFresh venv₀ venv types) :
    ∀ (e : Expr) (Δtop : VLCtx) (T : VExpr),
      (Δtop ++ Mp.vlctx).WF venv Us.length →
      (∀ x ∈ Δtop, ∃ A, x.2 = .vlam A) →
      TrExprS venv Us (Δtop ++ Mp.vlctx) e T →
      (checkPositivity stats ctor idx e).WF fun _ =>
        ∀ d, Compat Us params' level isUnsafe types stats.nindices d →
          d.params.length = params.length →
          d.Positive venv (Δtop ++ Mp.vlctx).toCtx Δtop.length T := by
  intro e
  induction e with
  | forallE name dom body bi _ ihb =>
    intro Δtop T hΔs htop hT
    cases hT with | forallE hdomT hbodyT hdom hbody =>
    rename_i dom' body'
    have hvl : ∀ x ∈ Δtop ++ Mp.vlctx, ∃ A, x.2 = .vlam A := by
      intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact htop x hx
      · exact (hMp.vlam_entries x hx).2
    unfold checkPositivity
    split
    · exact fun _ h => nomatch h
    · rename_i hdocc
      simp only [Bool.not_eq_true] at hdocc
      have hΔs' : VLCtx.WF venv Us.length (((none, .vlam dom') :: Δtop) ++ Mp.vlctx) :=
        ⟨hΔs, nofun, hdomT⟩
      refine (ihb ((none, .vlam dom') :: Δtop) body' hΔs' (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, rfl⟩
        · exact htop x hx) hbody).mono fun _ hpos d hd hdp => ?_
      have hpos := hpos d hd hdp
      obtain ⟨u, hdomS⟩ := hdomT
      obtain ⟨v, hbodyS⟩ := hbodyT
      refine .pi (A := dom') (B := body') ?_ ?_ hpos
      · rw [hd.uvars]
        exact ⟨_, VEnv.HasType.forallE hdomS hbodyS⟩
      · rw [hd.names]
        simpa using hB.not_mentions hind hΔs hvl hdom hdocc
  | _ =>
    intro Δtop T hΔs htop hT
    exact checkPositivity.WF_atom hUs hMp hpar hlev hind hB (fun _ _ _ _ h => by cases h)
      Δtop T hΔs htop hT

theorem _root_.Lean4Lean.VLCtx.IsDefEq.vlam_entries {env : VEnv} {U : Nat} {Δ₁ Δ₂ : VLCtx}
    (H : VLCtx.IsDefEq env U Δ₁ Δ₂) (h : ∀ x ∈ Δ₂, x.1.isSome ∧ ∃ A, x.2 = .vlam A) :
    ∀ x ∈ Δ₁, x.1.isSome ∧ ∃ A, x.2 = .vlam A := by
  induction H with
  | nil => nofun
  | cons _ _ hd ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨h1, A, h2⟩ := h _ (.head _)
      refine ⟨h1, ?_⟩
      cases hd with | vlam => exact ⟨_, rfl⟩ | vlet => cases h2
    · exact ih (fun x hx => h x (.tail _ hx)) x hx

/-- A check whose result is discarded, run unless `b`, before `y`. -/
theorem WF.unless_then {c : VContext} {b : Bool} {x : TypeChecker.M α} {y : M β}
    {Q : β → Prop} (hx : WF c (monadLift x : M α) fun _ => True) (hy : WF c y Q) :
    WF c (if b = true then y else do let _ ← liftM x; y) Q := by
  split
  · exact hy
  · exact WF.bind hx fun _ _ => hy

theorem _root_.Lean.Expr.eqv'_comm : ∀ {a b : Expr}, a.eqv' b = b.eqv' a := by
  intro a; induction a <;> intro b <;> cases b <;> simp only [Expr.eqv'] <;>
    simp_all [BEq.comm, Bool.and_comm]

theorem anySubterm_isLet_eq (e : Expr) : e.anySubterm (·.isLet) = e.anySub (·.isLet) :=
  anySubterm_eq (fun a b h => by
    cases a <;> cases b <;>
      simp only [(· == ·), Expr.eqv_eq, Expr.eqv', reduceCtorEq] at h <;> rfl) e

theorem _root_.Lean4Lean.VLCtx.toCtx_length_of_vlam :
    ∀ {Δ : VLCtx}, (∀ x ∈ Δ, ∃ A, x.2 = .vlam A) → Δ.toCtx.length = Δ.length
  | [], _ => rfl
  | (_, d) :: Δ, h => by
    obtain ⟨A, hA⟩ := h _ (.head _); cases hA
    simp [VLCtx.toCtx, VLCtx.toCtx_length_of_vlam fun x hx => h x (.tail _ hx)]

/-- Pushing a variable onto both, at the kernel's translation of its type however it is written. -/
theorem Ext.push_eq [VEnv.Injective] {m cb ρ} (H : Ext m cb ρ) {name : Name} {ty : Expr} {Ty T' : VExpr}
    {bi : BinderInfo} (hty : TrExprS cb.venv cb.lparams m.vlctx ty Ty)
    (hT : cb.venv.IsType cb.lparams.length m.vlctx.toCtx Ty) (e : Ty.lift' ρ = T') {h1 h2} :
    Ext (.vlam ⟨cb.ngen.curr⟩ name ty Ty bi m) (cb.push name ty T' bi h1 h2) ρ.cons := by
  subst e; exact H.push hty hT

/-- A check whose result is discarded, run unless `b`, before `y`, which may use what the check
establishes when it runs. -/
theorem WF.unless_then' {c : VContext} {b : Bool} {x : TypeChecker.M α} {y : M β}
    {Q : β → Prop} {Q₀ : Prop} (hx : WF c (monadLift x : M α) fun _ => Q₀)
    (hy : (b = false → Q₀) → WF c y Q) :
    WF c (if b = true then y else do let _ ← liftM x; y) Q := by
  split
  · exact hy fun h => by simp_all
  · exact WF.bind hx fun _ h => hy fun _ => h

theorem WF.if_then' {c : VContext} {b : Bool} {x : M α} {y : M β} {Q : β → Prop} {Q₀ : Prop}
    (hx : WF c x fun _ => Q₀) (hy : (b = true → Q₀) → WF c y Q) :
    WF c (if b = true then do let _ ← x; y else y) Q := by
  split
  · exact WF.bind hx fun _ h => hy fun _ => h
  · exact hy fun h => by simp_all

theorem WF.if_then_ignore {c : VContext} {b : Bool} {x : M α} {y : M β} {Q : β → Prop}
    (hy : WF c y Q) : WF c (if b = true then do let _ ← x; y else y) Q := by
  split
  · exact WF.bind (Q := fun _ => True) (fun _ _ => trivial) fun _ _ => hy
  · exact hy

theorem WF.unless_then_ignore {c : VContext} {b : Bool} {x : M α} {y : M β} {Q : β → Prop}
    (hy : WF c y Q) : WF c (if b = true then y else do let _ ← x; y) Q := by
  split
  · exact hy
  · exact WF.bind (Q := fun _ => True) (fun _ _ => trivial) fun _ _ => hy

/-- For each set `P` of the fields opened so far, whose views `Vs` mention none of the earlier
ones that are `P`, a context of the parameters and the fields that are not `P`, each at its view
with those removed, below the kernel's: what the kernel's checks of a later field can be run in. -/
def KeptInv (c : VContext) (Δk : VLCtx) (params Vs : List VExpr) : Prop :=
  ∀ P : Nat → Bool, (∀ j < Vs.length, P j = false → ∀ j' < j, P j' = true →
      (Vs[j]?.getD default).Skips 1 (j - 1 - j')) →
    ∃ mP ρP, Ext mP c ρP ∧
      mP.vlctx.toCtx = (keptTysBy Vs P Vs.length).reverse ++ params.reverse ∧
      VLCtx.FVLift' mP.vlctx Δk 0 (VConstructor.keptLiftBy P Vs.length) 0

/-- A check of a term without `let`s, run in the kernel's context, also checks it in any context
below it that keeps every variable its translation mentions: there it translates to the term
whose lift is its translation, a type. -/
theorem ensureType_kept [VEnv.Injective] {c : VContext} {mk : MLCtx} {ρ : Lift} (X : Ext mk c ρ)
    (hcl : ConstMap.Closed c.env.constants) (hl : ∀ x ∈ mk.vlctx, ∃ A, x.2 = .vlam A)
    {e : Expr} {E : VExpr} (hE : TrExprS c.venv c.lparams mk.vlctx e E) :
    WF c (monadLift (TypeChecker.ensureType e false) : M Expr) fun _ =>
      e.anySub (·.isLet) = false →
      ∀ mP ρP ρ', Ext mP c ρP → VLCtx.FVLift' mP.vlctx mk.vlctx 0 ρ' 0 →
        (∀ i, ρ'.Drops i → E.Skips' 1 i) →
        ∃ Y u, TrExprS c.venv c.lparams mP.vlctx e Y ∧
          c.venv.HasType c.lparams.length mP.vlctx.toCtx Y (.sort u) ∧ Y.lift' ρ' = E := by
  intro a ha hlet mP ρP ρ' XP W hs
  have hfv := TrExprS.fvarsIn_of_skips W hl hE hlet hs
  obtain ⟨Y, hY, u, u', -, hu, hYT⟩ := XP.ensureType' hcl hfv a ha
  refine ⟨Y, u', hY, hYT, ?_⟩
  have h1 := hY.weakFV' c.tc.Ewf.ordered W X.wf.tr.wf
  exact (h1.unique (TrExprS.IsUnique.all _) hE)

/-- A check of a term, run in the kernel's context, also checks it in any context below it that has
the variables the term mentions. -/
theorem ensureType_keptSyn [VEnv.Injective] {c : VContext} (hcl : ConstMap.Closed c.env.constants) {e : Expr} :
    WF c (monadLift (TypeChecker.ensureType e false) : M Expr) fun _ =>
      ∀ mP ρP, Ext mP c ρP → e.FVarsIn (· ∈ mP.vlctx.fvars) →
        ∃ Y u, TrExprS c.venv c.lparams mP.vlctx e Y ∧
          c.venv.HasType c.lparams.length mP.vlctx.toCtx Y (.sort u) := by
  intro a ha mP ρP XP hfv
  obtain ⟨Y, hY, u, u', -, hu, hYT⟩ := XP.ensureType' hcl hfv a ha
  exact ⟨Y, u', hY, hYT⟩

theorem validIndApp_tr_shape {venv : VEnv} {Us : List Name} (hUs : Us.Nodup)
    {stats : InductiveStats} {types : List InductiveType} {pfvs : List FVarId}
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = Us.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {Δ : VLCtx} {k : Nat} (hΔ : ParamsAt Δ k pfvs)
    {e : Expr} {E : VExpr} {j : Nat} (hval : isValidIndAppIdx stats j e.getAppFn e.getAppArgs = true)
    (hj : j < types.length) (hS : TrExprS venv Us Δ e E) :
    ∃ is, is.length = stats.nindices[j]! ∧
      E = .appN (.const types[j].name (VLevel.params Us.length))
        (VExpr.bvars pfvs.length k ++ is) ∧
      List.Forall₂ (TrExprS venv Us Δ) (e.getAppArgsList.drop pfvs.length) is ∧
      ∀ m (hm : m < (e.getAppArgsList.drop pfvs.length).length),
        hasIndOcc stats.indConsts (e.getAppArgsList.drop pfvs.length)[m] = false := by
  obtain ⟨hI, hsz, hpa, hocc⟩ := isValidIndAppIdx_true hval
  have hlenp : stats.params.size = pfvs.length := by
    rw [← Array.length_toList, hpar, List.length_map]
  have hjs : j < stats.indConsts.size := by rw [← Array.length_toList, hind]; simpa
  have hindj : stats.indConsts[j]! = .const types[j].name (Us.map .param) := by
    rw [getElem!_pos stats.indConsts j hjs, ← Array.getElem_toList]
    simp [hind, hlev]
  rw [hindj] at hI
  have hfn : e.getAppFn = .const types[j].name (Us.map .param) :=
    Expr.eqv'_const (by rw [← Expr.eqv_eq]; exact hI)
  have hargs : e.getAppArgs = e.getAppArgsList.toArray := Expr.getAppArgs_eq
  rw [← Expr.mkAppList_getAppArgsList e, hfn] at hS
  obtain ⟨F', as', rfl, hF, has⟩ := TrExprS.mkAppList_inv hS
  cases hF with | const _ hus _ => ?_
  rw [VLevel.mapM_ofLevel_params hUs] at hus; cases hus
  have hlen' : as'.length = pfvs.length + stats.nindices[j]! := by
    rw [← (Lean4Lean.List.Forall₂.length_eq has), ← hlenp, ← hsz, hargs]; simp
  have hparam : ∀ i (hi : i < pfvs.length), as'[i]? = some (.bvar (pfvs.length - 1 - i + k)) := by
    intro i hi
    have hka : i < e.getAppArgsList.length := by
      rw [(Lean4Lean.List.Forall₂.length_eq has), hlen']; omega
    have hpk : stats.params[i]! = .fvar (pfvs[i]'hi) := by
      rw [getElem!_pos stats.params i (by rw [hlenp]; exact hi), ← Array.getElem_toList]
      simp [hpar]
    have h1 := hpa i (by rw [hlenp]; exact hi)
    rw [hpk] at h1
    replace h1 : (Expr.fvar (pfvs[i]'hi) == e.getAppArgs[i]!) = true := by simpa [bne] using h1
    have h2 : e.getAppArgsList[i] = .fvar (pfvs[i]'hi) := by
      have := Expr.eqv'_fvar (by rw [← Expr.eqv_eq]; exact h1)
      rw [hargs] at this; simpa [List.getElem?_eq_getElem hka] using this
    obtain ⟨a', ha', htr⟩ := List.Forall₂.getElem?_l has (List.getElem?_eq_getElem hka)
    rw [ha']
    rw [h2] at htr
    cases htr with | fvar hf => ?_
    obtain ⟨_, hf'⟩ := hΔ i hi
    rw [hf'] at hf; cases hf; simp [Nat.add_comm]
  refine ⟨as'.drop pfvs.length, by simp [hlen'], ?_, ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop pfvs.length as']
    congr 2
    refine List.ext_getElem? fun m => ?_
    by_cases hm : m < pfvs.length
    · rw [List.getElem?_take, if_pos hm, hparam m hm]
      simp [VExpr.bvars, hm]
    · rw [List.getElem?_take, if_neg hm]
      simp [VExpr.bvars]; omega
  · refine List.forall₂_of_getElem? (by simp [Lean4Lean.List.Forall₂.length_eq has]) fun m a b ha hb => ?_
    simp only [List.getElem?_drop] at ha hb
    obtain ⟨b', hb', htr⟩ := List.Forall₂.getElem?_l has ha
    rw [hb'] at hb; cases hb; exact htr
  · intro m hm
    simp only [List.length_drop] at hm
    simp only [List.getElem_drop]
    have h1 := hocc (pfvs.length + m) (by omega) (by rw [hargs]; simp; omega)
    rw [hargs] at h1
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show pfvs.length + m < e.getAppArgsList.length by omega)] using h1

theorem WF.forIn_range_acc {c : VContext} {σ : Type} {n : Nat}
    {f : Nat → σ → M (ForInStep σ)} (I : Nat → σ → Prop)
    {s₀ : σ} (h0 : I 0 s₀)
    (H : ∀ i, i < n → ∀ s, I i s → WF c (f i s) fun r => ∃ s', r = .yield s' ∧ I (i + 1) s') :
    WF c (forIn [:n] s₀ f) fun s => I n s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have go : ∀ (l : List Nat) (k : Nat), (∀ i (hi : i < l.length), l[i] = k + i) →
      (∀ i, k ≤ i → i < k + l.length → ∀ s, I i s →
        WF c (f i s) fun r => ∃ s', r = .yield s' ∧ I (i + 1) s') →
      ∀ s, I k s → WF c (forIn l s f) fun s' => I (k + l.length) s' := by
    intro l
    induction l with
    | nil => intro k _ _ s hs; exact WF.pure hs
    | cons a l ih =>
      intro k hl hf s hs
      have hak := hl 0 (by simp); simp at hak; subst hak
      rw [List.forIn_cons]
      refine WF.bind (hf a (Nat.le_refl _) (by simp) s hs) fun r ⟨s', hr, hs'⟩ => ?_
      subst hr
      have h' := ih (a + 1) (fun i hi => by have := hl (i + 1) (by simp; omega); simp at this; omega)
        (fun i h1 h2 => hf i (by omega) (by simp; omega)) s' hs'
      simpa [show a + 1 + l.length = a + (a :: l).length by simp; omega] using h'
  have := go (List.range' [:n].start [:n].size [:n].step) 0
    (fun i hi => by simp [List.getElem_range'])
    (fun i _ h2 => H i (by simpa [Std.Legacy.Range.size] using h2)) s₀ h0
  simpa [Std.Legacy.Range.size] using this

theorem WF.forIn_list_acc {c : VContext} {α σ : Type} {l : List α}
    {f : α → σ → M (ForInStep σ)} (I : Nat → σ → Prop) {s₀ : σ} (h0 : I 0 s₀)
    (H : ∀ i (hi : i < l.length) s, I i s →
      WF c (f l[i] s) fun r => ∃ s', r = .yield s' ∧ I (i + 1) s') :
    WF c (forIn l s₀ f) fun s => I l.length s := by
  have go : ∀ (l : List α) (k : Nat),
      (∀ i (hi : i < l.length) s, I (k + i) s →
        WF c (f l[i] s) fun r => ∃ s', r = .yield s' ∧ I (k + i + 1) s') →
      ∀ s, I k s → WF c (forIn l s f) fun s' => I (k + l.length) s' := by
    intro l
    induction l with
    | nil => intro k _ s hs; exact WF.pure hs
    | cons a l ih =>
      intro k hf s hs
      rw [List.forIn_cons]
      refine WF.bind (hf 0 (by simp) s hs) fun r ⟨s', hr, hs'⟩ => ?_
      subst hr
      have h' := ih (k + 1) (fun i hi s hI => by
        have := hf (i + 1) (by simp; omega) s (by rwa [show k + (i + 1) = k + 1 + i by omega])
        simpa [show k + (i + 1) = k + 1 + i by omega] using this) s' hs'
      simpa [show k + 1 + l.length = k + (l.length + 1) by omega] using h'
  simpa using go l 0 (fun i hi s hI => by rw [Nat.zero_add] at hI ⊢; exact H i hi s hI) s₀ h0

theorem WF.forIn'_range_acc {c : VContext} {σ : Type} {n : Nat}
    {f : (a : Nat) → a ∈ [:n] → σ → M (ForInStep σ)} (I : Nat → σ → Prop)
    {s₀ : σ} (h0 : I 0 s₀)
    (H : ∀ i (hi : i ∈ [:n]) s, I i s →
      WF c (f i hi s) fun r => ∃ s', r = .yield s' ∧ I (i + 1) s') :
    WF c (forIn' [:n] s₀ f) fun s => I n s := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have go : ∀ (l : List Nat) (k : Nat)
      {g : (a : Nat) → a ∈ l → σ → M (ForInStep σ)},
      (∀ i (hi : i < l.length), l[i] = k + i) →
      (∀ a h s, I a s → WF c (g a h s) fun r => ∃ s', r = .yield s' ∧ I (a + 1) s') →
      ∀ s, I k s → WF c (forIn' l s g) fun s' => I (k + l.length) s' := by
    intro l
    induction l with
    | nil => intro k _ _ _ s hs; exact WF.pure hs
    | cons a l ih =>
      intro k g hl hf s hs
      have hak := hl 0 (by simp); simp at hak; subst hak
      rw [List.forIn'_cons]
      refine WF.bind (hf a (.head _) s hs) fun r ⟨s', hr, hs'⟩ => ?_
      subst hr
      have h' := ih (a + 1) (g := fun a' h' => g a' (.tail _ h'))
        (fun i hi => by have := hl (i + 1) (by simp; omega); simp at this; omega)
        (fun a' h' => hf a' _) s' hs'
      simpa [show a + 1 + l.length = a + (a :: l).length by simp; omega] using h'
  have := go (List.range' [:n].start [:n].size [:n].step) 0
    (g := fun a h => f a (Std.Legacy.Range.mem_of_mem_range' h))
    (fun i hi => by simp [List.getElem_range'])
    (fun a h => H a _) s₀ h0
  simpa [Std.Legacy.Range.size] using this

/-- Checking the parameter prefix of a constructor's type in `checkConstructors`. -/
theorem checkCtorParams.WF [VEnv.Injective] {Us : List Name} {stats : InductiveStats}
    {Mp : MLCtx} {pfvs : List FVarId} {params : List VExpr} (hMp : Mp.IsTele pfvs params)
    (hpar : stats.params.toList = pfvs.map .fvar) {n : Name} {c : VContext}
    (hU : c.lparams = Us) (henv : c.venv.WF) (hcl : ConstMap.Closed c.env.constants)
    (hMc : ∃ m hm, c.mlctx.dropN m hm = Mp) {t₀ : Expr} {C' : VExpr}
    (hC' : TrExprS c.venv Us [] t₀ C') :
    WF c (forIn [:stats.params.size] t₀ fun j ctype => do
      let .forallE _ dom body _ := ctype
        | throw <| .other s!"invalid return type for '{n}'"
      let param := stats.params[j]!
      unless ← isDefEq (dom.instantiateRevRange 0 j stats.params) (← getType param) do
        throw <| .other s!"arg #{j + 1} of '{n}' does not match inductive datatype parameters"
      pure (.yield body))
    fun ctype =>
      ∃ ps R Δc,
        ps.length = params.length ∧
        C' = .foralls ps R ∧
        c.venv.TeleDefEq Us.length [] ps params ∧
        VLCtx.IsDefEq c.venv Us.length Δc Mp.vlctx ∧
        Δc.toCtx = ps.reverse ∧
        TrExprS c.venv Us Δc (ctype.instantiateRev stats.params) R ∧
        declareConstructors.arity 0 t₀ = params.length + declareConstructors.arity 0 ctype ∧
        (ctype.instantiateRev stats.params).domStrips = t₀.domStrips.drop params.length ∧
        (params.length = 0 → ctype = t₀) ∧
        (∀ B : Name → Prop, spineIn (BFree B) t₀ →
          spineIn (BFree B) (ctype.instantiateRev stats.params)) ∧
        ∀ m, params.length + m ≤ t₀.leadingForalls →
          (∀ mP ρP, Ext mP c ρP → mP.vlctx = Mp.vlctx →
            (Expr.dropAfter 0 m (ctype.instantiateRev stats.params)).FVarsIn (· ∈ mP.vlctx.fvars) →
            TeleDoms c.venv Us mP.vlctx (Expr.dropAfter 0 m (ctype.instantiateRev stats.params))) →
          TeleDoms c.venv Us [] (Expr.dropAfter params.length m t₀) := by
  subst hU
  have hpl := hMp.length_eq
  have hlenp : stats.params.size = params.length := by
    rw [← Array.length_toList, hpar, List.length_map, hpl]
  obtain ⟨m₁, hm₁, hMc'⟩ := hMc
  let I : Nat → Expr → Prop := fun j ctype =>
    j ≤ params.length ∧
    ∃ ps R Δc, ∃ (hk : params.length - j ≤ Mp.length),
      ps.length = j ∧
      C' = .foralls ps R ∧
      c.venv.TeleDefEq c.lparams.length [] ps (params.take j) ∧
      VLCtx.IsDefEq c.venv c.lparams.length Δc (Mp.dropN (params.length - j) hk).vlctx ∧
      Δc.toCtx = ps.reverse ∧
      TrExprS c.venv c.lparams Δc (ctype.instantiateRev (stats.params.extract 0 j)) R ∧
      declareConstructors.arity 0 t₀ = j + declareConstructors.arity 0 ctype ∧
      (ctype.instantiateRev (stats.params.extract 0 j)).domStrips = t₀.domStrips.drop j ∧
      (j = 0 → ctype = t₀) ∧
      (∀ B : Name → Prop, spineIn (BFree B) t₀ →
        spineIn (BFree B) (ctype.instantiateRev (stats.params.extract 0 j))) ∧
      ∀ m, params.length + m ≤ t₀.leadingForalls →
        (∀ mP ρP, Ext mP c ρP → mP.vlctx = (Mp.dropN (params.length - j) hk).vlctx →
          (Expr.dropAfter (params.length - j) m
            (ctype.instantiateRev (stats.params.extract 0 j))).FVarsIn (· ∈ mP.vlctx.fvars) →
          TeleDoms c.venv c.lparams mP.vlctx
            (Expr.dropAfter (params.length - j) m
              (ctype.instantiateRev (stats.params.extract 0 j)))) →
        TeleDoms c.venv c.lparams [] (Expr.dropAfter params.length m t₀)
  refine (WF.forIn_range_acc I (s₀ := t₀) ?init ?step).mono fun ctype h => ?fin
  case init =>
    obtain ⟨hk0, hMp0⟩ := hMp.dropN_all
    have hex0 : stats.params.extract 0 0 = #[] := Array.extract_eq_empty_of_le (by simp)
    refine ⟨Nat.zero_le _, [], C', [], by rw [Nat.sub_zero]; exact hk0, rfl, rfl, .nil, ?_, rfl, ?_,
      by simp, by simp [hex0, Expr.instantiateRev_eq_instantiate'], fun _ => rfl,
      fun _ h => by simpa [hex0, Expr.instantiateRev_eq_instantiate'] using h, fun m _ H => ?_⟩
    · rw [MLCtx.dropN_congr (Nat.sub_zero _) _ hk0, hMp0]; exact .nil
    · simpa [hex0, Expr.instantiateRev_eq_instantiate'] using hC'
    · obtain ⟨ρ₀, X₀⟩ := Ext.nil c
      have h0 := H .nil ρ₀ X₀ (by rw [MLCtx.dropN_congr (Nat.sub_zero _) _ hk0, hMp0])
        (by
          simp only [Nat.sub_zero, hex0, Expr.instantiateRev_eq_instantiate',
            List.reverse_nil, Expr.instantiate'_nil]
          exact FVarsIn.dropAfter (hC'.fvarsIn.mono fun _ => nofun) _ _)
      simpa [hex0, Expr.instantiateRev_eq_instantiate'] using h0
  case step =>
    intro j hj ctype ⟨_, ps, R, Δc, hk, hpsl, hCeq, htele, hΔ, hΔctx, hR, har, hstrips, _, hfree, hTD⟩
    have hj' : j < params.length := by omega
    have hjp : j < pfvs.length := by omega
    cases ctype with
    | forallE name dom body bi =>
      dsimp only
      have hexj : stats.params.extract 0 j = ((pfvs.take j).map Expr.fvar).toArray := by
        apply Array.toList_inj.1
        rw [Array.toList_extract, hpar, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
          List.map_take, List.toList_toArray]
      have hexj1 : stats.params.extract 0 (j + 1) = (stats.params.extract 0 j).push (.fvar pfvs[j]) := by
        apply Array.toList_inj.1
        simp [Array.toList_extract, hpar, List.extract_eq_take_drop, List.take_add_one,
          List.getElem?_eq_getElem hjp]
      have hcl_ex : ∀ a ∈ stats.params.extract 0 j, a.looseBVarRange' = 0 := by
        rw [hexj]; intro a ha; rw [Array.mem_toArray, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl
      rw [Expr.instantiateRev_forallE hcl_ex] at hR hstrips hfree
      cases hR with | forallE hAT hBT hA hB' =>
      rename_i A B
      have hpi' : params.take (j + 1) = params.take j ++ [params[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj']; rfl
      have hfi' : pfvs.take (j + 1) = pfvs.take j ++ [pfvs[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjp]; rfl
      obtain ⟨hk', hT1⟩ := hMp.dropN' (params.length - (j + 1)) (by omega)
      rw [show params.length - (params.length - (j + 1)) = j + 1 by omega, hpi', hfi'] at hT1
      obtain ⟨name_j, ty_j, bi_j, m', hm', hm'T⟩ := hT1.snoc_inv
      have hm'eq : Mp.dropN (params.length - j) hk = m' := by
        rw [← MLCtx.dropN_congr (show params.length - (j + 1) + 1 = params.length - j by omega)
          (by omega) hk, ← MLCtx.dropN_dropN Mp _ 1 hk' (by simp [hm'])]
        simp [hm']
      rw [hm'eq] at hΔ
      have hn₁' : m₁ + (params.length - (j + 1)) ≤ c.mlctx.length := by
        have := MLCtx.length_dropN c.mlctx m₁ hm₁; rw [hMc'] at this; omega
      have hcm : c.mlctx.dropN (m₁ + (params.length - (j + 1))) hn₁' =
          .vlam pfvs[j] name_j ty_j params[j] bi_j m' := by
        rw [← MLCtx.dropN_dropN c.mlctx m₁ _ hm₁ (by rw [hMc']; exact hk'),
          MLCtx.dropN_of_eq hMc' _ hk', hm']
      have hwf := MLCtx.WF.dropN _ hn₁' c.mlctx_wf
      rw [hcm] at hwf
      obtain ⟨-, -, hty_j, -⟩ := hwf
      obtain ⟨d', hd', hd'ty⟩ := c.mlctx_wf.find?_dropN_vlam _ _ hcm
      rw [c.lctx_eq] at hd'
      have hpv : stats.params[j]! = .fvar pfvs[j] := by
        rw [getElem!_pos stats.params j hj, ← Array.getElem_toList]; simp [hpar]
      rw [hpv]
      refine WF.bind (getType.WF hd') fun ty₀ hty₀ => ?_
      subst hty₀; rw [hd'ty]
      obtain ⟨ρ', X'⟩ := AddInductive.Ext.dropN c _ hn₁'
      rw [hcm] at X'
      obtain ⟨ρ₀, X₀⟩ := X'.dropN' 1 (by simp [MLCtx.length])
      change Ext m' c ρ₀ at X₀
      obtain ⟨dk, hdk⟩ := hA.defeqDFC henv hΔ
      have hdkA := hA.uniq henv hΔ hdk
      rw [Expr.instantiateRevRange_eq]
      refine WF.bind (X₀.isDefEq' hcl hdk hty_j) fun b hb => ?_
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact WF.bind (Q := fun _ => False) .throw fun _ h => h.elim
      | true =>
        simp only [↓reduceIte]
        have hdd : c.venv.IsDefEqU c.lparams.length m'.vlctx.toCtx dk params[j] := hb rfl
        have hΔk := X₀.wf.tr.wf
        have hΔc := hΔ.wf
        have hAd : c.venv.IsDefEqU c.lparams.length m'.vlctx.toCtx A params[j] :=
          (hdkA.defeqDFC henv.ordered hΔ.defeqCtx).trans henv hΔk.toCtx hdd
        obtain ⟨u, hAS⟩ := hAT
        have hAd' : c.venv.IsDefEq c.lparams.length Δc.toCtx A params[j] (.sort u) :=
          (hAd.defeqDFC henv.ordered (hΔ.defeqCtx.symm henv.ordered)).of_l henv hΔc.toCtx hAS
        have hΔk' := X'.wf.tr.wf
        have hΔ' : VLCtx.IsDefEq c.venv c.lparams.length
            ((some (pfvs[j], ty_j.fvarsList), .vlam A) :: Δc)
            (MLCtx.vlam pfvs[j] name_j ty_j params[j] bi_j m').vlctx :=
          .cons hΔ (by rw [hΔ.fvars]; exact hΔk'.2.1) (.vlam hAd')
        have hR' : TrExprS c.venv c.lparams ((some (pfvs[j], ty_j.fvarsList), .vlam A) :: Δc)
            (body.instantiateRev (stats.params.extract 0 (j + 1))) B := by
          rw [hexj1, ← Expr.instantiateRev_push_body hcl_ex rfl, Lean.Expr.instantiate1_eq]
          exact hB'.inst_fvar henv.ordered hΔ'.wf
        refine WF.pure ⟨body, rfl, by omega, ps ++ [A], B,
          (some (pfvs[j], ty_j.fvarsList), .vlam A) :: Δc, hk', by simp [hpsl],
          by rw [hCeq, VExpr.foralls_append, VExpr.foralls_cons, VExpr.foralls_nil], ?_, ?_,
          by simp [VLCtx.toCtx, hΔctx], hR', ?_, ?_, fun h => absurd h (by omega), ?_, ?_⟩
        · rw [hpi']
          refine VEnv.TeleDefEq.append htele (VEnv.TeleDefEq.cons ?_ .nil)
          have hctx : (params.take j).reverse = m'.vlctx.toCtx := hm'T.toCtx.symm
          rw [List.append_nil, hctx]; exact hAd
        · rw [hm']; exact hΔ'
        · simp only [declareConstructors.arity, declareConstructors.arity_succ] at har ⊢; omega
        · rw [hexj1, ← Expr.instantiateRev_push_body hcl_ex rfl, Lean.Expr.instantiate1_eq,
            Lean.Expr.domStrips_instantiate1']
          have := congrArg List.tail hstrips
          simpa [Lean.Expr.domStrips] using this
        · intro B' hsp
          rw [hexj1, ← Expr.instantiateRev_push_body hcl_ex rfl]
          exact spineIn_inst1 trivial (hfree B' hsp).2
        · intro m hlen Hnext
          refine hTD m hlen fun mP ρP XP hmP hfv => ?_
          rw [hm'eq] at hmP
          have hpm : pfvs[j] ∉ m'.vlctx.fvars := (hΔk'.2.1 _ _ rfl).1
          rw [show params.length - j = params.length - (j + 1) + 1 by omega] at hfv ⊢
          rw [Expr.instantiateRev_forallE hcl_ex, Expr.dropAfter_forallE] at hfv ⊢
          have hfvb := hfv.2
          rw [hmP] at hfvb
          have hblf : (body.instantiateList (stats.params.extract 0 j).toList.reverse 1).leadingForalls =
              declareConstructors.arity 0 body := by
            rw [← Nat.add_zero (Expr.leadingForalls _), ← arity_leadingForalls _ 0]
            have h1 := declareConstructors.arity_instantiateRev_fvars
              (t := .forallE name dom body bi) (xs := pfvs.take j) (i := 0)
            rw [← hexj, Expr.instantiateRev_forallE hcl_ex] at h1
            simp only [declareConstructors.arity, declareConstructors.arity_succ] at h1
            omega
          have ht₀lf : t₀.leadingForalls = j + 1 + declareConstructors.arity 0 body := by
            rw [← Nat.add_zero t₀.leadingForalls, ← arity_leadingForalls t₀ 0, har]
            simp only [declareConstructors.arity, declareConstructors.arity_succ]; omega
          have h1 := Hnext _ _ X' (by rw [hm']) (by
            rw [hexj1, ← Expr.instantiateRev_push_body hcl_ex rfl, Lean.Expr.instantiate1_eq,
              ← Expr.dropAfter_instantiate1' rfl _ _ _ _ (by omega)]
            refine FVarsIn.instantiate1 (hfvb.mono fun x hx => ?_) ?_
            · simp only [MLCtx.vlctx, VLCtx.fvars_cons_some, List.mem_cons]; exact .inr hx
            · simp [FVarsIn, MLCtx.vlctx, VLCtx.fvars])
          rw [hexj1, ← Expr.instantiateRev_push_body hcl_ex rfl, Lean.Expr.instantiate1_eq,
            ← Expr.dropAfter_instantiate1' rfl _ _ _ _ (by omega)] at h1
          have h2 := h1.abstract (VLCtx.Abstract.zero (deps := ty_j.fvarsList))
          rw [FVarsIn.abstract_instantiate1
            (hfvb.mono fun x hx e => hpm (by rw [← e]; exact hx))] at h2
          have hAdk : c.venv.IsDefEq c.lparams.length Δc.toCtx A dk (.sort u) :=
            hdkA.of_l henv hΔc.toCtx hAS
          have e1 := ((hAd'.symm.trans hAdk).defeqDFC henv.ordered hΔ.defeqCtx)
          have e2 := hAdk.defeqDFC henv.ordered hΔ.defeqCtx
          rw [hmP]
          exact .cons hdk ⟨_, e2.hasType.2⟩
            (h2.defeqDFC henv (.cons (.refl henv.ordered X₀.wf.tr.wf) nofun (.vlam e1)))
    | _ => exact .throw
  case fin =>
    rw [hlenp] at h
    obtain ⟨_, ps, R, Δc, hk, hpsl, hCeq, htele, hΔ, hΔctx, hR, har, hstrips, h0, hfree, hTD⟩ := h
    have hexAll : stats.params.extract 0 params.length = stats.params := by
      rw [← hlenp]; simp
    have hdrop0 : Mp.dropN (params.length - params.length) hk = Mp := by
      rw [MLCtx.dropN_congr (Nat.sub_self _) _ (Nat.zero_le _)]; rfl
    rw [hexAll] at hR hstrips hfree hTD
    rw [hdrop0] at hΔ hTD
    rw [Nat.sub_self] at hTD
    rw [List.take_length] at htele
    exact ⟨ps, R, Δc, hpsl, hCeq, htele, hΔ, hΔctx, hR, har, hstrips, h0, hfree, hTD⟩

/-- The body of an expression after stripping all leading `∀` binders. -/
def _root_.Lean.Expr.forallsBody : Expr → Expr
  | .forallE _ _ body _ => body.forallsBody
  | e => e

theorem _root_.Lean.Expr.forallsBody_consumeFieldAnnotations' : ∀ e : Expr,
    e.consumeFieldAnnotations'.forallsBody = e.forallsBody
  | .forallE _ _ body _ => by
    simp only [Expr.consumeFieldAnnotations', Expr.forallsBody]
    exact forallsBody_consumeFieldAnnotations' body
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .app .. | .lam ..
  | .letE .. | .lit _ | .mdata .. | .proj .. => rfl

set_option maxHeartbeats 1000000 in
/-- `checkConstructors.loop`: checks each field of a constructor (parameters already instantiated)
and records the `deepWhnfField` normal forms abstracted over the preceding fields. -/
theorem checkConstructors.loop.WF [VEnv.Injective] {venv₀ : VEnv} {types : List InductiveType}
    {Us : List Name} (hUs : Us.Nodup) {stats : InductiveStats} {Mp : MLCtx} {pfvs : List FVarId}
    {params : List VExpr} (hMp : Mp.IsTele pfvs params)
    (hpar : stats.params.toList = pfvs.map .fvar) (hlev : stats.levels = Us.map .param)
    (hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels)
    {level : VLevel} (hres : VLevel.ofLevel Us stats.resultLevel = some level)
    {isUnsafe : Bool} {idx : Nat} {t₀ : InductiveType} (ht₀ : types[idx]? = some t₀) {n : Name} :
    ∀ fuel t i (bvs : List FVarId) (fields : List Expr) (c : VContext) (Δc : VLCtx) (mk : MLCtx)
      (ρ : Lift) R (N : List Nat) (Vs Dk : List VExpr),
      c.lparams = Us → c.venv.WF → ConstMap.Closed c.env.constants →
      bvs.length = Vs.length → Dk.length = Vs.length → fields.length = Vs.length →
      mk.IsTele (pfvs ++ bvs) (params ++ Vs) →
      (∃ hk, mk.dropN bvs.length hk = Mp) →
      Ext mk c ρ →
      KeptInv c mk.vlctx params Vs →
      (∀ k' D, Dk[k']? = some D → FieldKept c.venv Us.length params D Vs k') →
      (∀ k' (hk' : k' < Vs.length), ∃ N',
        TrExprS c.venv Us (bvCtx (Vs.take k') ++ Mp.vlctx) fields[k']! N' ∧
        c.venv.IsDefEqU Us.length ((Vs.take k').reverse ++ params.reverse) (Vs[k']) N') →
      VLCtx.IsDefEq c.venv Us.length Δc mk.vlctx →
      TrExprS c.venv Us Δc (t.instantiateRev (bvs.map .fvar).toArray) R →
      t.domStrips = N →
      AddInductive.WF c (checkConstructors.loop stats isUnsafe idx n t i
        (bvs.map .fvar).toArray fields.toArray fuel) fun res =>
        ∃ Ds ix,
          R = .foralls Ds (.appN (.const t₀.name (VLevel.params Us.length))
            (VExpr.bvars params.length (Vs.length + Ds.length) ++ ix)) ∧
          declareConstructors.arity 0 t = Ds.length ∧
          ix.length = stats.nindices[idx]! ∧
          res.size = Vs.length + Ds.length ∧
          (∀ k' (hk' : k' < (Vs ++ (Ds.zip N).map fun p => p.1.stripN p.2).length), ∃ N',
            TrExprS c.venv Us
              (bvCtx ((Vs ++ (Ds.zip N).map fun p => p.1.stripN p.2).take k') ++ Mp.vlctx)
              res[k']! N' ∧
            c.venv.IsDefEqU Us.length
              (((Vs ++ (Ds.zip N).map fun p => p.1.stripN p.2).take k').reverse ++ params.reverse)
              ((Vs ++ (Ds.zip N).map fun p => p.1.stripN p.2)[k']) N') ∧
          (BlockFresh venv₀ c.venv types → ∀ d, Compat Us params level isUnsafe types stats.nindices d →
            ix.all (!·.mentions d.names) ∧
            FieldsChecked c.venv d Δc.toCtx Vs.length Ds) ∧
          (∀ k' D, (Dk ++ Ds)[k']? = some D → FieldKept c.venv Us.length params D
            (Vs ++ (Ds.zip N).map fun p => p.1.stripN p.2) k') ∧
          (∀ m (mP : MLCtx) (ρP : Lift), Ext mP c ρP →
            m - Vs.length ≤ t.leadingForalls →
            (Expr.dropAfter 0 (m - Vs.length) (t.instantiateRev (bvs.map .fvar).toArray)).FVarsIn
              (· ∈ mP.vlctx.fvars) →
            TeleDoms c.venv Us mP.vlctx
              (Expr.dropAfter 0 (m - Vs.length) (t.instantiateRev (bvs.map .fvar).toArray))) ∧
          ∃ bvs' : List FVarId, (∀ x ∈ bvs', x ∉ pfvs) ∧
            isValidIndAppIdx stats idx
              (t.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppFn
              (t.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppArgs = true := by
  intro fuel
  induction fuel with
  | zero => intros; rw [checkConstructors.loop.eq_1]; exact .throw
  | succ fuel ih =>
  intro t i bvs fields c Δc mk ρ R N Vs Dk hU henv hcl hbvsl hDkl hfl hmkT ⟨hkMp, hMpDrop⟩
    X hKI hKF hFlds hΔ hR hN
  subst hU
  have hΔk : mk.vlctx.WF c.venv c.lparams.length := X.wf.tr.wf
  have hΔc := hΔ.wf
  have hpl := hMp.length_eq
  have hcl_bvs : ∀ a ∈ (bvs.map Expr.fvar).toArray, a.looseBVarRange' = 0 := by
    simp [Expr.looseBVarRange']
  have hlk : ∀ x ∈ mk.vlctx, ∃ A, x.2 = .vlam A := fun x hx => (hmkT.vlam_entries x hx).2
  by_cases hfa : ∃ name dom body bi, t = .forallE name dom body bi
  · obtain ⟨name, dom, body, bi, rfl⟩ := hfa
    rw [checkConstructors.loop.eq_2]
    rw [Expr.instantiateRev_forallE hcl_bvs] at hR
    cases hR with | forallE hAT hBT hA hB' =>
    rename_i A B
    obtain ⟨dk, hdk⟩ := hA.defeqDFC henv hΔ
    have hdkA := hA.uniq henv hΔ hdk
    have hdA : A = dk := hA.unique' (hΔ.isUniqueCtx hlk) (TrExprS.IsUnique.all _) hdk
    have hdomS : dom.annStrips = (dom.instantiateRev (bvs.map .fvar).toArray).annStrips := by
      have h1 := congrArg List.head? (Expr.domStrips_instantiateRev_fvars (t := .forallE name dom body bi) (xs := bvs))
      rw [Expr.instantiateRev_forallE hcl_bvs] at h1
      simpa [Lean.Expr.domStrips] using h1.symm
    have hNh : N = (dom.instantiateRev (bvs.map .fvar).toArray).annStrips :: body.domStrips := by
      rw [← hdomS]; exact hN.symm
    have hdrops {P : Nat → Bool} {E : VExpr}
        (hE : ∀ j < Vs.length, P j = true → E.Skips 1 (Vs.length - 1 - j)) :
        ∀ j, (VConstructor.keptLiftBy P Vs.length).Drops j → E.Skips' 1 j := by
      intro j hj
      obtain ⟨hjk, hPj⟩ := (keptLiftBy_drops P _ j).1 hj
      have := hE _ (by omega) hPj
      rw [show Vs.length - 1 - (Vs.length - 1 - j) = j by omega] at this
      exact VExpr.skips_iff.1 this
    let domI := dom.instantiateRev (bvs.map .fvar).toArray
    refine WF.bind (WF.and (WF.and (X.ensureType hcl hdk) (ensureType_kept X hcl hlk hdk))
        (ensureType_keptSyn hcl))
      fun s ⟨⟨⟨e', he', u, u', hs, hu, hty⟩, hKdom⟩, hKS⟩ => ?_
    subst hs
    have hdu : c.venv.HasType c.lparams.length mk.vlctx.toCtx dk (.sort u') := by
      have h3 := he'.uniq henv (.refl henv.ordered hΔk) hdk
      exact hty.defeqU_l henv hΔk.toCtx h3
    have hAu : c.venv.HasType c.lparams.length Δc.toCtx A (.sort u') :=
      (hdu.defeqDFC henv.ordered (hΔ.defeqCtx.symm henv.ordered)).defeqU_l henv hΔc.toCtx hdkA.symm
    by_cases hlv : (stats.resultLevel.isAlwaysZero ||
        stats.resultLevel.geq' (Expr.sort u).sortLevel!) = true
    · simp only [hlv, ↓reduceIte]
      have hlevel : level ≈ .zero ∨ u' ≤ level := by
        simp only [Bool.or_eq_true] at hlv
        rcases hlv with h | h
        · exact .inl ((ofLevel_isAlwaysZero_iff hres).1 h)
        · exact .inr (Level.geq'_wf hres hu (by simpa [Expr.sortLevel!] using h))
      refine WF.bind (Q := fun ndom => ∃ N', TrExprS c.venv c.lparams mk.vlctx ndom N' ∧
          c.venv.IsDefEqU c.lparams.length mk.vlctx.toCtx dk N') ?_ fun ndom ⟨N', hN', hdkN⟩ => ?_
      · unfold deepWhnfField
        refine WF.bind WF.read fun _ hr => ?_; subst hr
        exact (deepWhnfField.loop.WF (c₀ := c) _ [] domI c mk mk ρ (pfvs ++ bvs) (params ++ Vs)
          [] dk (fun _ => False) False henv hcl X (by simpa using hmkT) rfl ⟨Nat.zero_le _, rfl⟩
          hdk ⟨_, hdu⟩ nofun).mono fun ndom ⟨N', h1, h2, _, _⟩ => ⟨N', h1, h2⟩
      refine WF.if_then' (x := liftM (checkPositivity stats n i ndom))
        (Q₀ := BlockFresh venv₀ c.venv types →
          ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
            d.params.length = params.length →
            d.Positive c.venv mk.vlctx.toCtx Vs.length dk)
        (WF.liftExcept fun _ hok hB d hd hdp => by
          obtain ⟨Δf, hsplit, hΔfl, hΔfv, -⟩ := hmkT.vlctx_split bvs.length rfl hbvsl hkMp
          rw [hMpDrop] at hsplit
          have hposN := checkPositivity.WF hUs hMp hpar hlev hind hB ndom Δf N'
            (hsplit ▸ hΔk) (fun x hx => (hΔfv x hx).2) (hsplit ▸ hN') () hok d hd hdp
          rw [← hsplit, hΔfl, hbvsl] at hposN
          exact hposN.defeq henv (hd.uvars ▸ hΔk.toCtx) (hd.uvars ▸ hdkN.symm)) fun hposF' => ?_
      have hposF : isUnsafe = false → BlockFresh venv₀ c.venv types →
          ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
            d.params.length = params.length →
            d.Positive c.venv mk.vlctx.toCtx Vs.length dk := fun hs => hposF' (by simp [hs])
      generalize hfull : (if domI.anySubterm (·.isLet) then domI.zeta else domI) = full
      have hfk : TrExprS c.venv c.lparams mk.vlctx full dk := by
        subst hfull; split
        · exact hdk.zeta henv.ordered
        · exact hdk
      have hfullL : full.anySub (·.isLet) = false := by
        subst hfull; split
        · exact Lean.Expr.anySub_isLet_zeta _
        · rename_i h; simpa [anySubterm_isLet_eq] using h
      have hfulld : (full == domI) = true → full = domI := by
        intro h; subst hfull
        by_cases hl : domI.anySubterm (·.isLet) = true
        · rw [if_pos hl] at h ⊢; exfalso
          have := anySub_eqv (p := (·.isLet)) (fun a b h => by
            cases a <;> cases b <;>
              simp only [(· == ·), Expr.eqv_eq, Expr.eqv', reduceCtorEq] at h <;> rfl) h
          rw [Lean.Expr.anySub_isLet_zeta, ← anySubterm_isLet_eq, hl] at this; cases this
        · rw [if_neg hl]
      refine WF.unless_then' (x := TypeChecker.ensureType full false)
        (ensureType_kept X hcl hlk hfk) fun hKfull => ?_
      refine WF.bind consumeTypeAnnotations.WF fun _ ⟨hx, hok⟩ => ?_; subst hx
      obtain ⟨tys, hty₀, hdefty, -⟩ := TrExprS.consumeTypeAnnotations' henv hΔk hok hdk
        (Lean.Expr.StripHeads.true _)
      generalize hview : (if domI.consumeTypeAnnotations'.anySubterm (·.isLet) then
        domI.consumeTypeAnnotations'.zeta else domI.consumeTypeAnnotations') = view
      have hty' : TrExprS c.venv c.lparams mk.vlctx view tys := by
        subst hview; split
        · exact hty₀.zeta henv.ordered
        · exact hty₀
      have hviewL : view.anySub (·.isLet) = false := by
        subst hview; split
        · exact Lean.Expr.anySub_isLet_zeta _
        · rename_i h; simpa [anySubterm_isLet_eq] using h
      refine WF.unless_then' (x := TypeChecker.ensureType _ false)
        (ensureType_kept X hcl hlk hty') fun hKview => ?_
      have htysN : tys = A.stripN domI.annStrips := by
        have := hdk.consumeTypeAnnotations'_stripN
        rw [hdA]; exact hty₀.unique (TrExprS.IsUnique.all _) this
      have hStripOKN : c.venv.StripOKN domI.annStrips full := by
        have := hok.stripOKN; subst hfull; split
        · exact this.zeta
        · exact this
      have hD : ∀ mP ρP ρ', Ext mP c ρP → VLCtx.FVLift' mP.vlctx mk.vlctx 0 ρ' 0 →
          (∀ j, ρ'.Drops j → dk.Skips' 1 j) → ∃ Y u, TrExprS c.venv c.lparams mP.vlctx full Y ∧
            c.venv.HasType c.lparams.length mP.vlctx.toCtx Y (.sort u) ∧ Y.lift' ρ' = dk := by
        cases hfd : (full == domI)
        · exact hKfull hfd hfullL
        · have e := hfulld hfd; subst e; exact hKdom hfullL
      have hV : ∀ mP ρP ρ', Ext mP c ρP → VLCtx.FVLift' mP.vlctx mk.vlctx 0 ρ' 0 →
          (∀ j, ρ'.Drops j → tys.Skips' 1 j) → ∃ Y u, TrExprS c.venv c.lparams mP.vlctx view Y ∧
            c.venv.HasType c.lparams.length mP.vlctx.toCtx Y (.sort u) ∧ Y.lift' ρ' = tys := by
        cases hvf : (view == full)
        · exact hKview hvf hviewL
        · have htd : tys = dk := (hty'.eqv hvf).unique (TrExprS.IsUnique.all _) hfk
          intro mP ρP ρ' XP W hs
          obtain ⟨Y, u, hY, hYT, hYl⟩ := hD mP ρP ρ' XP W (htd ▸ hs)
          refine ⟨Y, u, hY.eqv ?_, hYT, hYl.trans htd.symm⟩
          simpa [(· == ·), Expr.eqv_eq, Lean.Expr.eqv'_comm] using hvf
      have htyT : c.venv.IsType c.lparams.length mk.vlctx.toCtx tys :=
        ⟨_, hdu.defeqU_l henv hΔk.toCtx hdefty⟩
      refine WF.withLocalDecl (X.trExprS hty') (X.isType htyT) ?_
      have X' := X.push (name := name) (bi := bi) hty' htyT
      have hΔk' := X'.wf.tr.wf
      have hAt : c.venv.IsDefEq c.lparams.length Δc.toCtx A tys (.sort u') := by
        have h1 := hdefty.defeqDFC henv.ordered (hΔ.defeqCtx.symm henv.ordered)
        exact (hdkA.trans henv hΔc.toCtx h1).of_l henv hΔc.toCtx hAu
      have hΔ' : VLCtx.IsDefEq c.venv c.lparams.length
          ((some (⟨c.ngen.curr⟩, view.fvarsList), .vlam A) :: Δc)
          (MLCtx.vlam ⟨c.ngen.curr⟩ name view tys bi mk).vlctx :=
        .cons hΔ (by rw [hΔ.fvars]; exact hΔk'.2.1) (.vlam hAt)
      have hR' : TrExprS c.venv c.lparams
          ((some (⟨c.ngen.curr⟩, view.fvarsList), .vlam A) :: Δc)
          (body.instantiateRev ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray) B := by
        have e : ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray =
            (bvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) := by simp
        rw [e, ← Expr.instantiateRev_push_body hcl_bvs rfl, Lean.Expr.instantiate1_eq]
        exact hB'.inst_fvar henv.ordered hΔ'.wf
      have hget : (Vs ++ [tys])[Vs.length]?.getD default = tys := by simp
      have hrestr {P : Nat → Bool} (hP : ∀ j < Vs.length + 1, P j = false → ∀ j' < j, P j' = true →
          ((Vs ++ [tys])[j]?.getD default).Skips 1 (j - 1 - j')) :
          ∀ j < Vs.length, P j = false → ∀ j' < j, P j' = true →
            (Vs[j]?.getD default).Skips 1 (j - 1 - j') := by
        intro j hj hPj j' hj' hPj'
        have := hP j (by omega) hPj j' hj' hPj'
        rwa [List.getElem?_append_left hj] at this
      have hFK : FieldKept c.venv c.lparams.length params A (Vs ++ [tys]) Vs.length := by
        intro P hP
        obtain ⟨mP, ρP, XP, hctxP, WP⟩ := hKI P (hrestr fun j hj _ => hP j (by omega))
        have htysS : ∀ j < Vs.length, P j = true → tys.Skips 1 (Vs.length - 1 - j) := by
          intro j hj hPj; have := hP _ (Nat.le_refl _) j hj hPj; rwa [hget] at this
        obtain ⟨Yv, uv, hYv, hYvT, hYvl⟩ := hV mP ρP _ XP WP (hdrops htysS)
        have hYv' : Yv = VConstructor.strippedTypeBy P Vs.length tys :=
          VExpr.lift'_inj.1 (hYvl.trans (VConstructor.strippedTypeBy_lift' htysS))
        rw [keptTysBy_append (by omega), hget]
        refine ⟨⟨uv, ?_⟩, fun hAS => ?_⟩
        · rw [← hYv', ← hctxP]; exact hYvT
        · have hdkS : ∀ j < Vs.length, P j = true → dk.Skips 1 (Vs.length - 1 - j) := hdA ▸ hAS
          obtain ⟨Yf, uf, hYf, -, hYfl⟩ := hD mP ρP _ XP WP (hdrops hdkS)
          have hYf' : Yf = VConstructor.strippedTypeBy P Vs.length A := by
            rw [hdA]; exact VExpr.lift'_inj.1 (hYfl.trans (VConstructor.strippedTypeBy_lift' hdkS))
          have hvf : Yv = Yf.stripN domI.annStrips := by
            apply VExpr.lift'_inj.1
            rw [hYvl, ← VExpr.stripN_lift', hYfl, htysN, hdA]
          have := TrExprS.stripN_defeq henv XP.wf.tr.wf hStripOKN hYf
          rw [← hvf, hYv', hYf', hctxP] at this; exact this
      have hKI' : KeptInv (c.push name view (tys.lift' ρ) bi (X.trExprS hty') (X.isType htyT))
          (MLCtx.vlam ⟨c.ngen.curr⟩ name view tys bi mk).vlctx params (Vs ++ [tys]) := by
        intro P hP
        rw [List.length_append, List.length_singleton] at hP ⊢
        obtain ⟨mP, ρP, XP, hctxP, WP⟩ := hKI P (hrestr hP)
        cases hPk : P Vs.length with
        | true =>
          refine ⟨mP, ρP.skipN 1, XP.skip (X.trExprS hty') (X.isType htyT), ?_, ?_⟩
          · rw [keptTysBy_succ, hPk, if_pos rfl, List.append_nil, keptTysBy_append (by omega)]
            exact hctxP
          · rw [VConstructor.keptLiftBy_succ, hPk]
            exact .skip_fvar _ (.vlam tys) WP
        | false =>
          have htysS : ∀ j < Vs.length, P j = true → tys.Skips 1 (Vs.length - 1 - j) := by
            intro j hj hPj; have := hP _ (by omega) hPk j hj hPj; rwa [hget] at this
          obtain ⟨Yv, uv, hYv, hYvT, hYvl⟩ := hV mP ρP _ XP WP (hdrops htysS)
          have hYv' : Yv = VConstructor.strippedTypeBy P Vs.length tys :=
            VExpr.lift'_inj.1 (hYvl.trans (VConstructor.strippedTypeBy_lift' htysS))
          have e1 : Yv.lift' ρP = tys.lift' ρ :=
            (XP.trExprS hYv).unique (TrExprS.IsUnique.all _) (X.trExprS hty')
          have XPp := XP.push_eq (name := name) (bi := bi) hYv ⟨_, hYvT⟩ e1
            (h1 := X.trExprS hty') (h2 := X.isType htyT)
          refine ⟨_, _, XPp, ?_, ?_⟩
          · show Yv :: mP.vlctx.toCtx = _
            rw [keptTysBy_succ, hPk, if_neg Bool.false_ne_true, keptTysBy_append (by omega), hget, hctxP, ← hYv']
            simp
          · rw [VConstructor.keptLiftBy_succ, hPk]
            have hsub : view.fvarsList ⊆ mP.vlctx.fvars := fun x hx =>
              (fvarsIn_iff.1 (TrExprS.fvarsIn_of_skips WP hlk hty' hviewL (hdrops htysS))).1 x hx
            have := VLCtx.FVLift'.cons_fvar (⟨c.ngen.curr⟩, view.fvarsList) (.vlam Yv) hsub WP
            simpa [VLocalDecl.lift', hYvl, VLocalDecl.depth] using this
      have hKF' : ∀ k' D, (Dk ++ [A])[k']? = some D →
          FieldKept c.venv c.lparams.length params D (Vs ++ [tys]) k' := by
        intro k' D h
        rcases Nat.lt_or_ge k' Dk.length with hk' | hk'
        · rw [List.getElem?_append_left hk'] at h
          exact (FieldKept.append (by omega) [tys]).2 (hKF k' D h)
        · rw [List.getElem?_append_right hk'] at h
          obtain ⟨rfl, rfl⟩ : k' = Dk.length ∧ A = D := by
            cases h' : k' - Dk.length <;> simp_all; omega
          rw [hDkl]; exact hFK
      have hnd_mk : (pfvs ++ bvs).Nodup := by
        have := hΔk.fvars_nodup; rw [hmkT.fvars] at this; exact List.nodup_reverse.1 this
      have habs : TrExprS c.venv c.lparams (bvCtx Vs ++ Mp.vlctx)
          (ndom.abstract (bvs.map .fvar).toArray) N' := by
        rw [Expr.abstract_fvars,
          Expr.abstract'_eq_abstractList (mk.noBV ▸ hN'.closed).looseBVarRange_le
            (List.nodup_append.1 hnd_mk).2.1]
        have := TrExprS.abstractTop bvs.length hmkT rfl hbvsl.symm hnd_mk hkMp [] nofun
          (by simpa using hN')
        rw [hMpDrop] at this; simpa using this
      have hFlds' : ∀ k' (hk' : k' < (Vs ++ [tys]).length), ∃ N'',
          TrExprS c.venv c.lparams (bvCtx ((Vs ++ [tys]).take k') ++ Mp.vlctx)
            (fields ++ [ndom.abstract (bvs.map .fvar).toArray])[k']! N'' ∧
          c.venv.IsDefEqU c.lparams.length
            (((Vs ++ [tys]).take k').reverse ++ params.reverse) ((Vs ++ [tys])[k']) N'' := by
        intro k' hk'
        simp only [List.length_append, List.length_singleton] at hk'
        rcases Nat.lt_or_ge k' Vs.length with hlt | hge
        · rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
            getElem!_pos (fields ++ [ndom.abstract (bvs.map .fvar).toArray]) k' (by simp; omega),
            List.getElem_append_left (by omega), ← getElem!_pos fields k' (by omega),
            List.getElem_append_left hlt]
          exact hFlds k' hlt
        · obtain rfl : k' = Vs.length := by omega
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
            getElem!_pos (fields ++ [ndom.abstract (bvs.map .fvar).toArray]) Vs.length (by simp; omega),
            List.getElem_append_right (by omega), List.getElem_append_right (Nat.le_refl _)]
          simp only [hfl, Nat.sub_self, List.getElem_cons_zero]
          refine ⟨N', habs, ?_⟩
          have hctx : mk.vlctx.toCtx = Vs.reverse ++ params.reverse := by
            rw [hmkT.toCtx, List.reverse_append]
          rw [← hctx]
          exact hdefty.symm.trans henv hΔk.toCtx hdkN
      have harr1 : (bvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) =
          ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray := by simp
      have harr2 : fields.toArray.push (ndom.abstract (bvs.map .fvar).toArray) =
          (fields ++ [ndom.abstract (bvs.map .fvar).toArray]).toArray := by simp
      rw [harr1, harr2]
      refine (ih body (i + 1) (bvs ++ [FVarId.mk c.ngen.curr])
        (fields ++ [ndom.abstract (bvs.map .fvar).toArray])
        (c.push name view (tys.lift' ρ) bi (X.trExprS hty') (X.isType htyT))
        _ _ _ B N.tail (Vs ++ [tys]) (Dk ++ [A]) rfl henv hcl
        (by simp [hbvsl]) (by simp [hDkl]) (by simp [hfl])
        (by simpa [List.append_assoc] using hmkT.vlam)
        ⟨by simp [MLCtx.length]; omega, by
          rw [MLCtx.dropN_congr (show (bvs ++ [FVarId.mk c.ngen.curr]).length = bvs.length + 1 by simp)
            _ (by simp [MLCtx.length]; omega)]; exact hMpDrop⟩
        X' hKI' hKF' hFlds' hΔ' hR' (by rw [hNh]; rfl)).mono fun res H => ?_
      obtain ⟨Ds, ix, hRe, har, hix, hsz, hresF, hchk, hKF2, hCD, hRV⟩ := H
      have hVseq : (Vs ++ [tys]) ++ (Ds.zip N.tail).map (fun p => p.1.stripN p.2) =
          Vs ++ ((A :: Ds).zip N).map (fun p => p.1.stripN p.2) := by
        rw [hNh]; simp [htysN, domI]
      refine ⟨A :: Ds, ix, ?_, ?_, hix, by simp only [List.length_append, List.length_singleton] at hsz; simp; omega, ?_, ?_, ?_, ?_, hRV⟩
      · rw [hRe]; simp [Nat.add_assoc, Nat.add_comm 1]
      · simp only [declareConstructors.arity, declareConstructors.arity_succ, har, List.length_cons]
      · intro k' hk'
        have h' := hresF k' (hVseq ▸ hk')
        simp only [hVseq] at h'
        exact h'
      · intro hB d hd
        obtain ⟨hall, hfc⟩ := hchk hB d hd
        have hfc' : FieldsChecked c.venv d (A :: Δc.toCtx) (Vs.length + 1) Ds := by
          simpa [VContext.push, VLCtx.toCtx] using hfc
        refine ⟨hall, .cons ⟨u', hd.uvars ▸ hAu, by rw [hd.level]; exact hlevel⟩ (fun hs => ?_) hfc'⟩
        have hpos := hposF (hd.isUnsafe ▸ hs) hB d hd (by rw [hd.params])
        have hΓ' : OnCtx Δc.toCtx (c.venv.IsType d.uvars) := hd.uvars ▸ hΔc.toCtx
        have hctx : c.venv.IsDefEqCtx d.uvars [] mk.vlctx.toCtx Δc.toCtx :=
          hd.uvars ▸ hΔ.defeqCtx.symm henv.ordered
        exact (hpos.defeqDFC henv.ordered hctx).defeq henv hΓ' (hd.uvars ▸ hdkA.symm)
      · intro k' D h
        rw [← hVseq]
        exact hKF2 k' D (by simpa using h)
      · -- dropped telescopes
        intro m mP ρP XP hlen hfv
        simp only [Expr.dropAfter_zero] at hfv ⊢
        rw [Expr.instantiateRev_forallE hcl_bvs] at hfv ⊢
        simp only [Expr.leadingForalls] at hlen
        have hxm : (⟨c.ngen.curr⟩ : FVarId) ∉ mP.vlctx.fvars := fun h =>
          c.ngen.not_reserves_self (c.reserved _ ((c.lctx_eq ▸ c.mlctx_wf.tr).find?_eq_some.1
            (Option.isSome_iff_exists.1 (XP.dom h))))
        have hxc : (Expr.fvar ⟨c.ngen.curr⟩).looseBVarRange' = 0 := rfl
        have hbodyInst : (body.instantiateList (bvs.map .fvar).reverse 1).instantiate1
            (.fvar ⟨c.ngen.curr⟩) =
            body.instantiateRev ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray := by
          have e : ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray =
              (bvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) := by simp
          rw [e]; exact Expr.instantiateRev_push_body hcl_bvs rfl
        by_cases hkeep : m - Vs.length = 0 ∨
            (body.instantiateList (bvs.map .fvar).reverse 1).hasLooseBVar' 0 = true
        · have hform : Expr.dropU (m - Vs.length)
              (.forallE name domI (body.instantiateList (bvs.map .fvar).reverse 1) bi) =
              .forallE name domI
                (Expr.dropU (m - (Vs.length + 1)) (body.instantiateList (bvs.map .fvar).reverse 1)) bi := by
            by_cases hz : m - Vs.length = 0
            · rw [hz, show m - (Vs.length + 1) = 0 by omega]; simp
            · have h := hkeep.resolve_left hz
              obtain ⟨m', hm'⟩ : ∃ m', m - Vs.length = m' + 1 := ⟨m - Vs.length - 1, by omega⟩
              rw [hm', Expr.dropU_forallE, if_pos h, show m - (Vs.length + 1) = m' by omega]
          rw [hform] at hfv ⊢
          obtain ⟨AP, uP, hAP, hAPT⟩ := hKS mP ρP XP hfv.1
          have hΔP := XP.wf.tr.wf
          obtain ⟨tysP, htyP₀, hdefP, -⟩ := TrExprS.consumeTypeAnnotations' henv hΔP hok hAP
            (Lean.Expr.StripHeads.true _)
          have htyP : TrExprS c.venv c.lparams mP.vlctx view tysP := by
            rw [← hview]; split
            · exact htyP₀.zeta henv.ordered
            · exact htyP₀
          have htyPT : c.venv.IsType c.lparams.length mP.vlctx.toCtx tysP :=
            ⟨_, hAPT.defeqU_l henv hΔP.toCtx hdefP⟩
          have e1 : tysP.lift' ρP = tys.lift' ρ :=
            (XP.trExprS htyP).unique (TrExprS.IsUnique.all _) (X.trExprS hty')
          have XPp := XP.push_eq (name := name) (bi := bi) htyP htyPT e1
            (h1 := X.trExprS hty') (h2 := X.isType htyT)
          have hblf : (body.instantiateList (bvs.map .fvar).reverse 1).leadingForalls =
              body.leadingForalls := by
            rw [← Nat.add_zero (Expr.leadingForalls _), ← arity_leadingForalls _ 0,
              ← Nat.add_zero body.leadingForalls, ← arity_leadingForalls body 0]
            have h1 := declareConstructors.arity_instantiateRev_fvars
              (t := .forallE name dom body bi) (xs := bvs) (i := 0)
            rw [Expr.instantiateRev_forallE hcl_bvs] at h1
            simp only [declareConstructors.arity, declareConstructors.arity_succ] at h1
            omega
          have h1 := hCD m _ _ XPp (by simp; omega) (by
            simp only [List.length_append, List.length_singleton, Expr.dropAfter_zero]
            rw [← hbodyInst, Lean.Expr.instantiate1_eq,
              ← Expr.dropU_instantiate1' hxc _ _ _ (by omega)]
            refine FVarsIn.instantiate1 (hfv.2.mono fun x hx => ?_) ?_
            · simp only [MLCtx.vlctx, VLCtx.fvars_cons_some, List.mem_cons]; exact .inr hx
            · simp [FVarsIn, MLCtx.vlctx, VLCtx.fvars])
          simp only [List.length_append, List.length_singleton, Expr.dropAfter_zero] at h1
          rw [← hbodyInst, Lean.Expr.instantiate1_eq,
            ← Expr.dropU_instantiate1' hxc _ _ _ (by omega)] at h1
          have h2 := h1.abstract (VLCtx.Abstract.zero (deps := view.fvarsList))
          rw [FVarsIn.abstract_instantiate1
            (hfv.2.mono fun x hx e => hxm (by rw [← e]; exact hx))] at h2
          have e2 : c.venv.IsDefEq c.lparams.length mP.vlctx.toCtx tysP AP (.sort uP) :=
            hdefP.symm.of_l henv hΔP.toCtx (by
              have := (hdefP.of_l henv hΔP.toCtx hAPT).hasType.2; exact this)
          exact .cons hAP ⟨_, hAPT⟩
            (h2.defeqDFC henv (.cons (.refl henv.ordered hΔP) nofun (.vlam e2)))
        · obtain ⟨hmk0, hbody⟩ : m - Vs.length ≠ 0 ∧
              (body.instantiateList (bvs.map .fvar).reverse 1).hasLooseBVar' 0 = false := by
            simpa [not_or] using hkeep
          obtain ⟨m', hm'⟩ : ∃ m', m - Vs.length = m' + 1 := ⟨m - Vs.length - 1, by omega⟩
          have hform : Expr.dropU (m - Vs.length)
              (.forallE name domI (body.instantiateList (bvs.map .fvar).reverse 1) bi) =
              Expr.dropU (m - (Vs.length + 1))
                ((body.instantiateList (bvs.map .fvar).reverse 1).lowerLooseBVars' 1 1) := by
            rw [hm', Expr.dropU_forallE, if_neg (by simp [hbody]),
              show m - (Vs.length + 1) = m' by omega]
          have hbi : body.instantiateRev ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray =
              (body.instantiateList (bvs.map .fvar).reverse 1).lowerLooseBVars' 1 1 := by
            rw [← hbodyInst, Lean.Expr.instantiate1_eq]
            exact (Lean.Expr.lowerLooseBVars_eq_instantiate (k := 0) hbody).symm
          rw [hform] at hfv ⊢
          have XPs := XP.skip (X.trExprS hty') (X.isType htyT) (name := name) (bi := bi)
          have h1 := hCD m mP _ XPs (by simp; omega) (by
            simp only [List.length_append, List.length_singleton, Expr.dropAfter_zero, hbi]; exact hfv)
          simp only [List.length_append, List.length_singleton, Expr.dropAfter_zero, hbi] at h1
          exact h1
    · simp only [hlv, Bool.false_eq_true, ↓reduceIte]
      exact WF.bind (Q := fun _ => False) .throw fun _ h => h.elim
  · rw [checkConstructors.loop.eq_3 _ _ _ _ _ _ _ _ _ fun name dom body bi h =>
      hfa ⟨name, dom, body, bi, h⟩]
    split
    · rename_i hval'
      rw [Expr.withApp_eq] at hval'
      have hidx : idx < types.length := (List.getElem?_eq_some_iff.1 ht₀).1
      have ht₀' : types[idx] = t₀ := (List.getElem?_eq_some_iff.1 ht₀).2
      have hvlc : ∀ x ∈ Δc, ∃ A, x.2 = .vlam A := fun x hx =>
        (hΔ.vlam_entries hmkT.vlam_entries x hx).2
      obtain ⟨Δf, hsplit, hΔfl, hΔfv, -⟩ := hmkT.vlctx_split bvs.length rfl hbvsl hkMp
      rw [hMpDrop] at hsplit
      have hPAk : ParamsAt mk.vlctx Vs.length pfvs := by
        rw [hsplit]
        have := ParamsAt.tele hMp (hsplit ▸ hΔk.fvwf) hΔfv
        rwa [hΔfl, hbvsl] at this
      have hPA : ParamsAt Δc Vs.length pfvs := hPAk.defeq hΔ hlk
      obtain ⟨ix, hixl, hRe, hixTr, hixOcc⟩ := validIndApp_tr_shape hUs hpar hlev hind hPA hval'
        hidx hR
      have hfb : t.forallsBody = t := by
        cases t with
        | forallE => exact (hfa ⟨_, _, _, _, rfl⟩).elim
        | _ => rfl
      have hnd_mk : (pfvs ++ bvs).Nodup := by
        have := hΔk.fvars_nodup; rw [hmkT.fvars] at this; exact List.nodup_reverse.1 this
      refine WF.pure ⟨[], ix, ?_, ?_, hixl, by simp [hfl], ?_, ?_, ?_, ?_,
        ⟨bvs, fun x hx hxp => (List.nodup_append.1 hnd_mk).2.2 x hxp x hx rfl, by rw [hfb]; exact hval'⟩⟩
      · rw [hRe, ht₀', hpl]; simp
      · cases t with
        | forallE => exact (hfa ⟨_, _, _, _, rfl⟩).elim
        | _ => simp [declareConstructors.arity]
      · intro k' hk'
        simp only [List.zip_nil_left, List.map_nil, List.append_nil] at hk' ⊢
        rw [getElem!_pos fields.toArray k' (by simp; omega), List.getElem_toArray,
          ← getElem!_pos fields k' (by omega)]
        exact hFlds k' hk'
      · intro hB d hd
        refine ⟨?_, .nil⟩
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        have hm' : m < ((t.instantiateRev (bvs.map .fvar).toArray).getAppArgsList.drop pfvs.length).length := by
          rw [Lean4Lean.List.Forall₂.length_eq hixTr]; exact hm
        obtain ⟨a, ha, htr⟩ := List.Forall₂.getElem?_r hixTr (List.getElem?_eq_getElem hm)
        rw [List.getElem?_eq_getElem hm'] at ha; cases ha
        have := hB.not_mentions hind hΔc hvlc htr (hixOcc m hm')
        rw [hd.names]; simp [this]
      · intro k' D h; simpa using hKF k' D (by simpa using h)
      · intro m mP ρP _ _ _
        have hfaI : ∀ name dom body bi,
            t.instantiateRev (bvs.map .fvar).toArray ≠ .forallE name dom body bi :=
          Expr.instantiateRev_not_forallE fun name dom body bi h => hfa ⟨name, dom, body, bi, h⟩
        have hic : stats.indConsts[idx]! = .const types[idx].name stats.levels := by
          rw [getElem!_pos stats.indConsts idx (by rw [← Array.length_toList, hind]; simpa),
            ← Array.getElem_toList]; simp [hind]
        have hhead := (isValidIndAppIdx_true hval').1
        rw [hic] at hhead
        rw [Expr.dropAfter_of_not_forallE hfaI]
        refine .nil hfaI (fun j h => ?_) (fun x h => ?_) <;>
          (rw [h] at hhead; simp [Expr.getAppFn, (· == ·), Expr.eqv_eq, Expr.eqv'] at hhead)
    · exact .throw

theorem _root_.Lean.Expr.SuppIn.zeta_bfree {B : Name → Prop} :
    ∀ {e : Expr}, e.SuppIn (BFree B) → e.zeta.SuppIn (BFree B) := by
  intro e
  induction e with
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    rintro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ _ _ _ ih2 ih3 =>
    rintro ⟨_, h2, h3⟩
    rw [Expr.zeta, Lean.Expr.instantiate1_eq]
    exact Expr.SuppIn.instantiate1 (ih2 h2) (ih3 h3)
  | mdata _ _ ih | proj _ _ _ ih => exact fun h => ih h
  | _ => intro h; exact h

/-- `checkConstructors.loop`: when the constructor's domains, parameters and environment outside
`B` are free of `B`, so are all recorded field normal forms. -/
theorem checkConstructors.loop.WF_free [VEnv.Injective] {stats : InductiveStats} {Mp : MLCtx}
    {pfvs : List FVarId} {params : List VExpr} (hMp : Mp.IsTele pfvs params)
    {isUnsafe : Bool} {idx : Nat} {n : Name} {B : Name → Prop} :
    ∀ fuel t i (bvs : List FVarId) (fields : List Expr) (c : VContext) (Δc : VLCtx) (mk : MLCtx)
      (ρ : Lift) (R : VExpr) (Vs : List VExpr),
      c.venv.WF → ConstMap.Closed c.env.constants →
      bvs.length = Vs.length →
      mk.IsTele (pfvs ++ bvs) (params ++ Vs) →
      Ext mk c ρ →
      VLCtx.IsDefEq c.venv c.lparams.length Δc mk.vlctx →
      TrExprS c.venv c.lparams Δc (t.instantiateRev (bvs.map .fvar).toArray) R →
      (∀ fv d, mk.lctx.find? fv = some d →
        d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) →
      (∀ m ci, c.env.find? m = some ci → ¬B m → ci.SuppIn fun k => ¬B k) →
      (∀ m, B m → Environment.primitives.contains m = false) →
      ¬B `_inhabitedExprDummy →
      spineIn (BFree B) (t.instantiateRev (bvs.map .fvar).toArray) →
      (∀ f ∈ fields, f.SuppIn (BFree B)) →
      AddInductive.WF c (checkConstructors.loop stats isUnsafe idx n t i
        (bvs.map .fvar).toArray fields.toArray fuel) fun res =>
        ∀ f ∈ res, f.SuppIn (BFree B) := by
  intro fuel
  induction fuel with
  | zero => intros; rw [checkConstructors.loop.eq_1]; exact .throw
  | succ fuel ih =>
  intro t i bvs fields c Δc mk ρ R Vs henv hcl hbvsl hmkT X hΔ hR hctxB henvB hprimB hdummyB hsp hflds
  have hcl_bvs : ∀ a ∈ (bvs.map Expr.fvar).toArray, a.looseBVarRange' = 0 := by
    simp [Expr.looseBVarRange']
  by_cases hfa : ∃ name dom body bi, t = .forallE name dom body bi
  · obtain ⟨name, dom, body, bi, rfl⟩ := hfa
    rw [checkConstructors.loop.eq_2]
    rw [Expr.instantiateRev_forallE hcl_bvs] at hR hsp
    cases hR with | forallE hAT hBT hA hB' =>
    rename_i A B'
    obtain ⟨dk, hdk⟩ := hA.defeqDFC henv hΔ
    have hdkA := hA.uniq henv hΔ hdk
    have hΔk := X.wf.tr.wf
    have hΔc := hΔ.wf
    let domI := dom.instantiateRev (bvs.map .fvar).toArray
    refine WF.bind (X.ensureType hcl hdk) fun s ⟨e', he', u, u', hs, hu, hty⟩ => ?_
    subst hs
    have hdu : c.venv.HasType c.lparams.length mk.vlctx.toCtx dk (.sort u') := by
      have h3 := he'.uniq henv (.refl henv.ordered hΔk) hdk
      exact hty.defeqU_l henv hΔk.toCtx h3
    have hAu : c.venv.HasType c.lparams.length Δc.toCtx A (.sort u') :=
      (hdu.defeqDFC henv.ordered (hΔ.defeqCtx.symm henv.ordered)).defeqU_l henv hΔc.toCtx hdkA.symm
    by_cases hlv : (stats.resultLevel.isAlwaysZero ||
        stats.resultLevel.geq' (Expr.sort u).sortLevel!) = true
    · simp only [hlv, ↓reduceIte]
      refine WF.bind (Q := fun ndom => ndom.SuppIn (BFree B)) ?_ fun ndom hndomB => ?_
      · unfold deepWhnfField
        refine WF.bind WF.read fun _ hr => ?_; subst hr
        exact (deepWhnfField.loop.WF (c₀ := c) _ [] domI c mk mk ρ (pfvs ++ bvs) (params ++ Vs)
          [] dk B True henv hcl X (by simpa using hmkT) rfl ⟨Nat.zero_le _, rfl⟩
          hdk ⟨_, hdu⟩ (fun _ => ⟨hsp.1, hctxB, henvB, hprimB, hdummyB⟩)).mono
            fun ndom ⟨_, _, _, hB', _⟩ => hB' trivial
      refine WF.if_then_ignore ?_
      refine WF.unless_then_ignore ?_
      refine WF.bind consumeTypeAnnotations.WF fun _ ⟨hx, hok⟩ => ?_; subst hx
      obtain ⟨tys, hty₀, hdefty, -⟩ := TrExprS.consumeTypeAnnotations' henv hΔk hok hdk
        (Lean.Expr.StripHeads.true _)
      generalize hview : (if domI.consumeTypeAnnotations'.anySubterm (·.isLet) then
        domI.consumeTypeAnnotations'.zeta else domI.consumeTypeAnnotations') = view
      have hty' : TrExprS c.venv c.lparams mk.vlctx view tys := by
        subst hview; split
        · exact hty₀.zeta henv.ordered
        · exact hty₀
      have hviewB : view.SuppIn (BFree B) := by
        subst hview; split
        · exact hsp.1.consumeTypeAnnotations'.zeta_bfree
        · exact hsp.1.consumeTypeAnnotations'
      have htyT : c.venv.IsType c.lparams.length mk.vlctx.toCtx tys :=
        ⟨_, hdu.defeqU_l henv hΔk.toCtx hdefty⟩
      refine WF.unless_then_ignore ?_
      refine WF.withLocalDecl (X.trExprS hty') (X.isType htyT) ?_
      have X' := X.push (name := name) (bi := bi) hty' htyT
      have hAt : c.venv.IsDefEq c.lparams.length Δc.toCtx A tys (.sort u') := by
        have h1 := hdefty.defeqDFC henv.ordered (hΔ.defeqCtx.symm henv.ordered)
        exact (hdkA.trans henv hΔc.toCtx h1).of_l henv hΔc.toCtx hAu
      have hΔ' : VLCtx.IsDefEq c.venv c.lparams.length
          ((some (⟨c.ngen.curr⟩, view.fvarsList), .vlam A) :: Δc)
          (MLCtx.vlam ⟨c.ngen.curr⟩ name view tys bi mk).vlctx :=
        .cons hΔ (by rw [hΔ.fvars]; exact X'.wf.tr.wf.2.1) (.vlam hAt)
      have hR' : TrExprS c.venv c.lparams
          ((some (⟨c.ngen.curr⟩, view.fvarsList), .vlam A) :: Δc)
          (body.instantiateRev ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray) B' := by
        have e : ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray =
            (bvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) := by simp
        rw [e, ← Expr.instantiateRev_push_body hcl_bvs rfl, Lean.Expr.instantiate1_eq]
        exact hB'.inst_fvar henv.ordered hΔ'.wf
      have harr1 : (bvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) =
          ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray := by simp
      have harr2 : fields.toArray.push (ndom.abstract (bvs.map .fvar).toArray) =
          (fields ++ [ndom.abstract (bvs.map .fvar).toArray]).toArray := by simp
      rw [harr1, harr2]
      refine ih body (i + 1) (bvs ++ [FVarId.mk c.ngen.curr])
        (fields ++ [ndom.abstract (bvs.map .fvar).toArray])
        (c.push name view (tys.lift' ρ) bi (X.trExprS hty') (X.isType htyT))
        _ _ _ B' (Vs ++ [tys])
        henv hcl (by simp [hbvsl]) (by simpa [List.append_assoc] using hmkT.vlam) X' hΔ' hR'
        (fun fv d hd => ?_) henvB hprimB hdummyB ?_ ?_
      · change (mk.lctx.mkLocalDecl _ name view bi).find? fv = some d at hd
        rw [LocalContext.find?_mkLocalDecl X.wf.tr.1 X'.wf.2.1] at hd
        split at hd
        · cases hd; exact ⟨hviewB, trivial⟩
        · exact hctxB fv d hd
      · have e : ((bvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray =
            (bvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) := by simp
        rw [e, ← Expr.instantiateRev_push_body hcl_bvs rfl]
        exact spineIn_inst1 trivial hsp.2
      · intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact hflds f hf
        · simp only [List.mem_singleton] at hf; subst hf
          exact hndomB.abstract_fvars_bfree
    · simp only [hlv, Bool.false_eq_true, ↓reduceIte]
      exact WF.bind (Q := fun _ => False) .throw fun _ h => h.elim
  · rw [checkConstructors.loop.eq_3 _ _ _ _ _ _ _ _ _ fun name dom body bi h =>
      hfa ⟨name, dom, body, bi, h⟩]
    split
    · exact WF.pure fun f hf => hflds f (Array.mem_toList_iff.2 hf)
    · exact .throw

theorem WF.forIn_list {c : VContext} {α σ : Type} {l : List α} {f : α → σ → M (ForInStep σ)}
    {P : α → Prop}
    (H : ∀ a ∈ l, ∀ s, WF c (f a s) fun r => P a ∧ ∃ s', r = .yield s') :
    ∀ {init : σ}, WF c (forIn l init f) fun _ => ∀ a ∈ l, P a := by
  induction l with
  | nil => intro init; exact WF.pure nofun
  | cons a l ih =>
    intro init
    rw [List.forIn_cons]
    refine WF.bind (H a (.head _) init) fun r ⟨hp, s', hr⟩ => ?_
    subst hr
    refine (ih fun b hb s => H b (.tail _ hb) s).mono fun _ h b hb => ?_
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hp
    · exact h b hb

theorem WF.forIn'_list {c : VContext} {σ : Type} :
    ∀ {l : List Nat} {f : (a : Nat) → a ∈ l → σ → M (ForInStep σ)} {P : Nat → Prop},
    (∀ a (h : a ∈ l), ∀ s, WF c (f a h s) fun r => P a ∧ ∃ s', r = .yield s') →
    ∀ {init : σ}, WF c (forIn' l init f) fun _ => ∀ a ∈ l, P a
  | [], _, _, _, _ => WF.pure nofun
  | a :: l, f, P, H, init => by
    rw [List.forIn'_cons]
    refine WF.bind (H a (.head _) init) fun r ⟨hp, s', hr⟩ => ?_
    subst hr
    refine (WF.forIn'_list (l := l) (fun b hb s => H b (.tail _ hb) s)).mono fun _ h b hb => ?_
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hp
    · exact h b hb

theorem WF.forIn'_range {c : VContext} {σ : Type} {n : Nat}
    {f : (a : Nat) → a ∈ [:n] → σ → M (ForInStep σ)} {P : Nat → Prop}
    (H : ∀ a (h : a ∈ [:n]), ∀ s, WF c (f a h s) fun r => P a ∧ ∃ s', r = .yield s')
    {init : σ} : WF c (forIn' [:n] init f) fun _ => ∀ a < n, P a := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine (WF.forIn'_list fun a h s => H a _ s).mono fun _ h a ha => h a ?_
  simp [List.mem_range'_1, Std.Legacy.Range.size]; omega
/-- `checkConstructors.loop` only appends to its `fields` accumulator. -/
theorem checkConstructors.loop_prefix {stats : InductiveStats} {isUnsafe : Bool} {idx : Nat}
    {n : Name} : ∀ fuel t i bvs fields (ctx : Context) res,
    checkConstructors.loop stats isUnsafe idx n t i bvs fields fuel ctx = .ok res →
    ∃ tail, res.toList = fields.toList ++ tail
  | 0, _, _, _, _, _, _, h => by rw [checkConstructors.loop.eq_1] at h; cases h
  | fuel + 1, t, i, bvs, fields, ctx, res, h => by
    by_cases hfa : ∃ name dom body bi, t = .forallE name dom body bi
    · obtain ⟨name, dom, body, bi, rfl⟩ := hfa
      rw [checkConstructors.loop.eq_2] at h
      simp only [Bind.bind, ReaderT.bind, Except.bind] at h
      cases h1 : (liftM (ensureType (dom.instantiateRev bvs) false) : M Expr) ctx with
      | error _ => rw [h1] at h; cases h
      | ok s =>
        rw [h1] at h
        by_cases hlv : (stats.resultLevel.isAlwaysZero || stats.resultLevel.geq' s.sortLevel!) = true
        · simp only [hlv, ↓reduceIte, Bind.bind, ReaderT.bind, Except.bind] at h
          cases h2 : (deepWhnfField (dom.instantiateRev bvs)) ctx with
          | error _ => rw [h2] at h; cases h
          | ok ndom =>
            rw [h2] at h
            have hstep : ∀ (e₁ : Expr) (y : M (Array Expr)),
                (if (!isUnsafe) = true then do liftM (checkPositivity stats n i e₁); y else y) ctx = .ok res →
                y ctx = .ok res := by
              intro e₁ y hy
              by_cases hs : (!isUnsafe) = true
              · simp only [hs, ↓reduceIte, Bind.bind, ReaderT.bind, Except.bind] at hy
                cases hc : (liftM (checkPositivity stats n i e₁) : M Unit) ctx with
                | error _ => rw [hc] at hy; cases hy
                | ok _ => rw [hc] at hy; exact hy
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy; exact hy
            have hunless : ∀ (b : Bool) (u : M Expr) (y : M (Array Expr)),
                (if b = true then y else do let _ ← u; y) ctx = .ok res → y ctx = .ok res := by
              intro b u y hy
              by_cases hb : b = true
              · simp only [hb, ↓reduceIte] at hy; exact hy
              · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bind.bind, ReaderT.bind, Except.bind] at hy
                cases hc : u ctx with
                | error _ => rw [hc] at hy; cases hy
                | ok _ => rw [hc] at hy; exact hy
            replace h := hstep _ _ h
            replace h := hunless _ _ _ h
            simp only [Bind.bind, ReaderT.bind, Except.bind] at h
            cases h5 : (consumeTypeAnnotations (dom.instantiateRev bvs)) ctx with
            | error _ => rw [h5] at h; cases h
            | ok view0 =>
              rw [h5] at h
              replace h := hunless _ _ _ h
              obtain ⟨tail, htail⟩ := checkConstructors.loop_prefix fuel body (i + 1)
                (bvs.push (.fvar ⟨ctx.ngen.curr⟩)) (fields.push (ndom.abstract bvs)) _ res h
              exact ⟨ndom.abstract bvs :: tail, by simpa using htail⟩
        · simp only [hlv, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    · rw [checkConstructors.loop.eq_3 _ _ _ _ _ _ _ _ _ fun name dom body bi h =>
        hfa ⟨name, dom, body, bi, h⟩] at h
      split at h
      · cases h; exact ⟨[], by simp⟩
      · cases h

/-- When a constructor without parameters starts with an axiom, the first recorded normal form is
that axiom itself. -/
theorem checkConstructors.loop.WF_first [VEnv.Injective] {stats : InductiveStats}
    {isUnsafe : Bool} {idx : Nat} {n nm m : Name} {us : List Level} {b : Expr} {bi : BinderInfo}
    {ax : AxiomVal} {c : VContext} (hax : c.env.find? m = some (.axiomInfo ax))
    (fuel : Nat) (i : Nat) :
    AddInductive.WF c (checkConstructors.loop stats isUnsafe idx n (.forallE nm (.const m us) b bi) i #[] #[] fuel)
      fun res => ∀ h : 0 < res.size, res[0] = .const m us := by
  cases fuel with
  | zero => rw [checkConstructors.loop.eq_1]; exact .throw
  | succ fuel =>
    rw [checkConstructors.loop.eq_2]
    have hinst : (Expr.const m us).instantiateRev #[] = .const m us := by
      simp [Expr.instantiateRev_eq_instantiate']
    rw [hinst]
    refine WF.bind (Q := fun _ => True) (fun _ _ => trivial) fun s _ => ?_
    by_cases hlv : (stats.resultLevel.isAlwaysZero || stats.resultLevel.geq' s.sortLevel!) = true
    · simp only [hlv, ↓reduceIte]
      refine WF.bind (Q := (· = .const m us)) ?_ fun ndom hndom => ?_
      · unfold deepWhnfField
        refine WF.bind WF.read fun _ hr => ?_; subst hr
        cases c.fuel.inductiveFuel with
        | zero => rw [deepWhnfField.loop]; exact .throw
        | succ f =>
          rw [deepWhnfField.loop]
          refine WF.bind (whnf_const_axiom.WF hax) fun e₁ he₁ => ?_
          subst he₁
          refine WF.bind (Q := (· = c.lctx)) (fun _ h => by cases h; rfl) fun _ hl => ?_
          subst hl
          exact WF.pure (LocalContext.mkBinding_eq (isLambda := false) (lctx := c.lctx) (xs := []) (b := .const m us))
      subst hndom
      refine WF.if_then_ignore ?_
      refine WF.unless_then_ignore ?_
      refine WF.bind (Q := fun _ => True) (fun _ _ => trivial) fun _ _ => ?_
      refine WF.unless_then_ignore ?_
      intro res hres hpos
      obtain ⟨tail, htail⟩ := checkConstructors.loop_prefix fuel b (i + 1) _ _ _ res hres
      have habs : (Expr.const m us).abstract #[] = .const m us := by
        rw [show (#[] : Array Expr) = (([] : List FVarId).map .fvar).toArray from rfl,
          Expr.abstract_fvars]; rfl
      rw [habs] at htail
      have h0 : res.toList[0]? = some (.const m us) := by rw [htail]; rfl
      simpa [Array.getElem?_eq_getElem hpos] using h0
    · simp only [hlv, Bool.false_eq_true, ↓reduceIte]
      exact WF.bind (Q := fun _ => False) .throw fun _ h => h.elim

/-- What `checkConstructors` records about one constructor `ct` of type `t` in `cd : CtorData`. -/
structure CtorDataOK (c : VContext) (Mp : TypeChecker.MLCtx) (pfvs : List FVarId)
    (params : List VExpr) (stats : InductiveStats) (idx : Nat) (t : InductiveType)
    (ct : Constructor) (cd : CtorData) : Prop where
  ctorTr : ∃ C', TrExprS c.venv c.lparams [] ct.type C'
  spec : ∀ C', TrExprS c.venv c.lparams [] ct.type C' →
    ∃ ps Ds Vs ix,
      C' = .foralls (ps ++ Ds) (.appN (.const t.name (VLevel.params c.lparams.length))
        (VExpr.bvars params.length Ds.length ++ ix)) ∧
      c.venv.IsType c.lparams.length [] C' ∧
      ps.length = params.length ∧
      declareConstructors.arity 0 ct.type = ps.length + Ds.length ∧
      declareConstructors.arity 0 cd.type = Ds.length ∧
      c.venv.TeleDefEq c.lparams.length [] ps params ∧
      Vs.length = Ds.length ∧
      TrExprS c.venv c.lparams Mp.vlctx cd.type
        (.foralls Vs (.appN (.const t.name (VLevel.params c.lparams.length))
          (VExpr.bvars params.length Ds.length ++ ix))) ∧
      (∀ k D V, Ds[k]? = some D → Vs[k]? = some V →
        c.venv.IsDefEqU c.lparams.length ((Vs.take k).reverse ++ params.reverse) D V ∧
        D.StripsToBy (fun n => (∃ v, c.env.find? n = some (.defnInfo v)) ∧ c.venv.AnnotDef n) V ∧
        V = D.stripN ((ct.type.domStrips.drop params.length)[k]?.getD 0)) ∧
      cd.fields.size = Ds.length ∧
      (∀ k V, Vs[k]? = some V → ∃ N,
        TrExprS c.venv c.lparams (bvCtx (Vs.take k) ++ Mp.vlctx) cd.fields[k]! N ∧
        c.venv.IsDefEqU c.lparams.length ((Vs.take k).reverse ++ params.reverse) V N)
  free : ∀ (B : Name → Prop),
    spineIn (BFree B) ct.type →
    (∀ n, B n → Environment.primitives.contains n = false) →
    ¬B `_inhabitedExprDummy →
    (∀ n ci, c.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m) →
    (∀ fv d, Mp.lctx.find? fv = some d → d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) →
    ∀ f ∈ cd.fields, f.SuppIn (BFree B)
  first : params.length = 0 → ∀ nm D b bi, ct.type = .forallE nm D b bi →
    D.consumeTypeAnnotations' = D →
    (∃ b', cd.type = .forallE nm D b' bi) ∧
    ∀ n us ax, D = .const n us → c.env.find? n = some (.axiomInfo ax) →
      ∀ h : 0 < cd.fields.size, cd.fields[0] = .const n us
  resValid : ∃ bvs' : List FVarId, (∀ x ∈ bvs', x ∉ pfvs) ∧
    isValidIndAppIdx stats idx
      (cd.type.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppFn
      (cd.type.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppArgs = true

/-- `CtorDataOK` for every constructor of every type in the block, for a given parameter context. -/
def CtorDataAll (c : VContext) (Mp : TypeChecker.MLCtx) (pfvs : List FVarId)
    (params : List VExpr) (types : List InductiveType) (stats : InductiveStats) : Prop :=
  List.Forall₂ (fun (cs : Array CtorData) (p : InductiveType × Nat) =>
    List.Forall₂ (CtorDataOK c Mp pfvs params stats p.2 p.1) p.1.ctors cs.toList)
    stats.ctors.toList types.zipIdx

/-- `CtorDataAll` for whichever parameter context `c₁` provides. -/
def CtorDataFor (c₁ c : VContext) (params : List VExpr) (types : List InductiveType)
    (stats : InductiveStats) : Prop :=
  ∀ (k₁ : Nat) (hk₁ : k₁ ≤ c₁.mlctx.length) (pfvs : List FVarId),
    (c₁.mlctx.dropN k₁ hk₁).IsTele pfvs params → stats.params.toList = pfvs.map .fvar →
    CtorDataAll c (c₁.mlctx.dropN k₁ hk₁) pfvs params types stats

theorem TypesData.withCtors {c₀ c : VContext} {nparams : Nat} {types : List InductiveType}
    {stats params level typeTr} (hT : TypesData c₀ nparams types stats c params level typeTr)
    (ctors : Array (Array CtorData)) :
    TypesData c₀ nparams types { stats with ctors } c params level typeTr :=
  ⟨hT.base, hT.paramsCtx, hT.nparams, hT.params_tele, hT.levels, hT.resultLevel, hT.isNotZero,
    hT.nindices, hT.indConsts, hT.typeTr_length, hT.types⟩

/-- One constructor of the `idx`th type, as `checkConstructors` checks it. -/
theorem checkCtor.WF [VEnv.Injective] {c₀ c₁ c : VContext} {nparams : Nat} {types : List InductiveType}
    {stats params level typeTr} (hT : TypesData c₀ nparams types stats c₁ params level typeTr)
    (hc : c.mlctx = c₁.mlctx) (hU : c.lparams = c₁.lparams) (hle : c₀.venv ≤ c.venv)
    (hconst : ∀ (j : Nat) (t : InductiveType) (T' : VExpr), types[j]? = some t →
      typeTr[j]? = some T' → c.venv.constants t.name = some ⟨c.lparams.length, T'⟩)
    (hUs : c.lparams.Nodup) (hcl : ConstMap.Closed c.env.constants)
    {isUnsafe : Bool} {idx : Nat} {t : InductiveType}
    (ht : types[idx]? = some t) (ct : Constructor)
    {α : Type} {k : Expr → Array Expr → M α} {Q : α → Prop}
    (hk : ∀ ctype fields,
      (BlockFresh c₀.venv c.venv types →
        ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
        ∀ nidx, stats.nindices[idx]? = some nidx → CtorChecked c.venv c.lparams d t nidx ct) →
      (∀ k₁ hk₁ pfvs, (c₁.mlctx.dropN k₁ hk₁).IsTele pfvs params →
        stats.params.toList = pfvs.map .fvar →
        CtorDataOK c (c₁.mlctx.dropN k₁ hk₁) pfvs params stats idx t ct { type := ctype, fields }) →
      AddInductive.WF c (k ctype fields) Q) :
    AddInductive.WF c (do
      liftM (c.env.checkNoMVarNoFVar ct.name ct.type)
      let _ ← liftM (TypeChecker.checkType ct.type)
      let ctype ← forIn [:stats.params.size] ct.type fun j ctype => do
        let .forallE _ dom body _ := ctype
          | throw <| .other s!"invalid return type for '{ct.name}'"
        let param := stats.params[j]!
        unless ← isDefEq (dom.instantiateRevRange 0 j stats.params) (← getType param) do
          throw <| .other s!"arg #{j + 1} of '{ct.name}' does not match inductive datatype parameters"
        pure (.yield body)
      let rawType := ctype.instantiateRev stats.params
      let fields ← checkConstructors.loop stats isUnsafe idx ct.name rawType stats.params.size
        #[] #[] (← readThe Context).fuel.inductiveFuel
      let ctype ← liftM (consumeFieldAnnotations c.env rawType)
      k ctype fields) Q := by
  refine WF.bind (WF.liftExcept (checkNoMVarNoFVar.WF _ _ _)) fun _ hfv => ?_
  obtain ⟨ρ₀, X₀⟩ := AddInductive.Ext.nil c
  refine WF.bind (X₀.checkType hcl (hfv.mono nofun)) fun _ hty => ?_
  have hCex : ∃ C', TrExprS c.venv c.lparams [] ct.type C' := by
    obtain ⟨e', -, -, he', -⟩ := hty; exact ⟨e', he'⟩
  have hb := hT.base
  have henv : c.venv.WF := c.envAt.tr.wf
  have hlev : stats.levels = c.lparams.map .param := by rw [hT.levels, hU, hb.lparams]
  have hres : VLevel.ofLevel c.lparams stats.resultLevel = some level := by
    rw [hU, hb.lparams]; exact hT.resultLevel
  have hind : stats.indConsts.toList = types.map fun T => .const T.name stats.levels := by
    rw [hT.indConsts, List.take_of_length_le (by rw [hT.nindices.symm.trans hT.nindices]; omega)]
  let stepM : M CtorData := do
    let ctype ← forIn [:stats.params.size] ct.type fun j ctype => do
      let .forallE _ dom body _ := ctype
        | throw <| .other s!"invalid return type for '{ct.name}'"
      let param := stats.params[j]!
      unless ← isDefEq (dom.instantiateRevRange 0 j stats.params) (← getType param) do
        throw <| .other s!"arg #{j + 1} of '{ct.name}' does not match inductive datatype parameters"
      pure (.yield body)
    let rawType := ctype.instantiateRev stats.params
    let fields ← checkConstructors.loop stats isUnsafe idx ct.name rawType stats.params.size
      #[] #[] (← readThe Context).fuel.inductiveFuel
    let ctype ← liftM (consumeFieldAnnotations c.env rawType)
    pure ({ type := ctype, fields } : CtorData)
  have hstep : AddInductive.WF c stepM
    fun cd =>
      (BlockFresh c₀.venv c.venv types →
        ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
        ∀ nidx, stats.nindices[idx]? = some nidx → CtorChecked c.venv c.lparams d t nidx ct) ∧
      (∀ k₁ hk₁ pfvs, (c₁.mlctx.dropN k₁ hk₁).IsTele pfvs params →
        stats.params.toList = pfvs.map .fvar →
        CtorDataOK c (c₁.mlctx.dropN k₁ hk₁) pfvs params stats idx t ct cd) := by
    intro cd hcd
    have key : ∀ (k₁ : Nat) (hk₁ : k₁ ≤ c₁.mlctx.length) (pfvs : List FVarId),
        (c₁.mlctx.dropN k₁ hk₁).IsTele pfvs params → stats.params.toList = pfvs.map .fvar →
        (BlockFresh c₀.venv c.venv types →
          ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
          ∀ nidx, stats.nindices[idx]? = some nidx → CtorChecked c.venv c.lparams d t nidx ct) ∧
        CtorDataOK c (c₁.mlctx.dropN k₁ hk₁) pfvs params stats idx t ct cd := by
      intro k₁ hk₁ pfvs hMp hpar
      let Mp := c₁.mlctx.dropN k₁ hk₁
      have hMc : ∃ m hm, c.mlctx.dropN m hm = Mp := ⟨k₁, hc ▸ hk₁, MLCtx.dropN_of_eq hc _ _⟩
      obtain ⟨ρp, Xp⟩ := AddInductive.Ext.dropN c k₁ (hc ▸ hk₁)
      have hXp : Ext Mp c ρp := by
        have e : c.mlctx.dropN k₁ (hc ▸ hk₁) = Mp := MLCtx.dropN_of_eq hc _ _
        rwa [e] at Xp
      have hrun : ∀ (C' : VExpr), TrExprS c.venv c.lparams [] ct.type C' →
          ∃ ps Ds Vs ix,
            C' = .foralls (ps ++ Ds) (.appN (.const t.name (VLevel.params c.lparams.length))
              (VExpr.bvars params.length Ds.length ++ ix)) ∧
            c.venv.IsType c.lparams.length [] C' ∧
            ps.length = params.length ∧
            declareConstructors.arity 0 ct.type = ps.length + Ds.length ∧
            declareConstructors.arity 0 cd.type = Ds.length ∧
            c.venv.TeleDefEq c.lparams.length [] ps params ∧
            Vs.length = Ds.length ∧
            TrExprS c.venv c.lparams Mp.vlctx cd.type
              (.foralls Vs (.appN (.const t.name (VLevel.params c.lparams.length))
                (VExpr.bvars params.length Ds.length ++ ix))) ∧
            (∀ k D V, Ds[k]? = some D → Vs[k]? = some V →
              c.venv.IsDefEqU c.lparams.length ((Vs.take k).reverse ++ params.reverse) D V ∧
              D.StripsToBy (fun n => (∃ v, c.env.find? n = some (.defnInfo v)) ∧ c.venv.AnnotDef n) V ∧
              V = D.stripN ((ct.type.domStrips.drop params.length)[k]?.getD 0)) ∧
            cd.fields.size = Ds.length ∧
            (∀ k V, Vs[k]? = some V → ∃ N,
              TrExprS c.venv c.lparams (bvCtx (Vs.take k) ++ Mp.vlctx) cd.fields[k]! N ∧
              c.venv.IsDefEqU c.lparams.length ((Vs.take k).reverse ++ params.reverse) V N) ∧
            (BlockFresh c₀.venv c.venv types → ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
              ∀ nidx, stats.nindices[idx]? = some nidx → CtorChecked c.venv c.lparams d t nidx ct) ∧
            (∀ (B : Name → Prop), spineIn (BFree B) ct.type →
              (∀ n, B n → Environment.primitives.contains n = false) →
              ¬B `_inhabitedExprDummy →
              (∀ n ci, c.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m) →
              (∀ fv d, Mp.lctx.find? fv = some d → d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) →
              ∀ f ∈ cd.fields, f.SuppIn (BFree B)) ∧
            (params.length = 0 → ∀ nm D b bi, ct.type = .forallE nm D b bi →
              D.consumeTypeAnnotations' = D →
              (∃ b', cd.type = .forallE nm D b' bi) ∧
              ∀ n us ax, D = .const n us → c.env.find? n = some (.axiomInfo ax) →
                ∀ h : 0 < cd.fields.size, cd.fields[0] = .const n us) ∧
            (∃ bvs' : List FVarId, (∀ x ∈ bvs', x ∉ pfvs) ∧
              isValidIndAppIdx stats idx
                (cd.type.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppFn
                (cd.type.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppArgs = true) := by
        intro C' hC'
        have hwf1 : AddInductive.WF c stepM (fun (cd : CtorData) =>
            ∃ ps Ds Vs ix,
              C' = .foralls (ps ++ Ds) (.appN (.const t.name (VLevel.params c.lparams.length))
                (VExpr.bvars params.length Ds.length ++ ix)) ∧
              c.venv.IsType c.lparams.length [] C' ∧
              ps.length = params.length ∧
              declareConstructors.arity 0 ct.type = ps.length + Ds.length ∧
              declareConstructors.arity 0 cd.type = Ds.length ∧
              c.venv.TeleDefEq c.lparams.length [] ps params ∧
              Vs.length = Ds.length ∧
              TrExprS c.venv c.lparams Mp.vlctx cd.type
                (.foralls Vs (.appN (.const t.name (VLevel.params c.lparams.length))
                  (VExpr.bvars params.length Ds.length ++ ix))) ∧
              (∀ k D V, Ds[k]? = some D → Vs[k]? = some V →
                c.venv.IsDefEqU c.lparams.length ((Vs.take k).reverse ++ params.reverse) D V ∧
                D.StripsToBy (fun n => (∃ v, c.env.find? n = some (.defnInfo v)) ∧ c.venv.AnnotDef n) V ∧
                V = D.stripN ((ct.type.domStrips.drop params.length)[k]?.getD 0)) ∧
              cd.fields.size = Ds.length ∧
              (∀ k V, Vs[k]? = some V → ∃ N,
                TrExprS c.venv c.lparams (bvCtx (Vs.take k) ++ Mp.vlctx) cd.fields[k]! N ∧
                c.venv.IsDefEqU c.lparams.length ((Vs.take k).reverse ++ params.reverse) V N) ∧
              (BlockFresh c₀.venv c.venv types → ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
                ∀ nidx, stats.nindices[idx]? = some nidx → CtorChecked c.venv c.lparams d t nidx ct) ∧
              (∀ (B : Name → Prop), spineIn (BFree B) ct.type →
                (∀ n, B n → Environment.primitives.contains n = false) →
                ¬B `_inhabitedExprDummy →
                (∀ n ci, c.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m) →
                (∀ fv d, Mp.lctx.find? fv = some d → d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) →
                ∀ f ∈ cd.fields, f.SuppIn (BFree B)) ∧
              (params.length = 0 → ∀ nm D b bi, ct.type = .forallE nm D b bi →
                D.consumeTypeAnnotations' = D →
                (∃ b', cd.type = .forallE nm D b' bi) ∧
                ∀ n us ax, D = .const n us → c.env.find? n = some (.axiomInfo ax) →
                  ∀ h : 0 < cd.fields.size, cd.fields[0] = .const n us) ∧
              (∃ bvs' : List FVarId, (∀ x ∈ bvs', x ∉ pfvs) ∧
                isValidIndAppIdx stats idx
                  (cd.type.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppFn
                  (cd.type.forallsBody.instantiateRev (bvs'.map .fvar).toArray).getAppArgs = true)) := by
          refine WF.bind (checkCtorParams.WF hMp hpar rfl henv hcl hMc hC') fun ctype hP => ?_
          obtain ⟨ps, R, Δc, hpsl, hCeq, htele, hΔ, hΔctx, hR, har, hstrips, hp0, hfreeP, hTDP⟩ := hP
          let rawType := ctype.instantiateRev stats.params
          refine WF.bind WF.read fun _ hr => ?_; subst hr
          have hKI0 : KeptInv c Mp.vlctx params [] := fun P _ =>
            ⟨Mp, ρp, hXp, by simpa [keptTysBy, VConstructor.keptIdxBy] using hMp.toCtx, .refl⟩
          have hR0 : rawType.instantiateRev (([] : List FVarId).map .fvar).toArray = rawType := by
            simp [Expr.instantiateRev_eq_instantiate']
          have hloop1 := checkConstructors.loop.WF (venv₀ := c₀.venv) hUs hMp hpar hlev hind hres ht
            (n := ct.name) (isUnsafe := isUnsafe) c.fuel.inductiveFuel rawType stats.params.size [] []
            c Δc Mp ρp R rawType.domStrips [] [] rfl henv hcl rfl rfl rfl (by simpa using hMp)
            ⟨Nat.zero_le _, rfl⟩ hXp hKI0 (fun _ _ h => by simp at h) (fun _ h => by simp at h)
            hΔ (by rw [hR0]; exact hR) rfl
          have hloop2 : AddInductive.WF c (checkConstructors.loop stats isUnsafe idx ct.name rawType stats.params.size
              #[] #[] c.fuel.inductiveFuel) fun fields =>
              ∀ (B : Name → Prop), spineIn (BFree B) ct.type →
                (∀ n, B n → Environment.primitives.contains n = false) →
                ¬B `_inhabitedExprDummy →
                (∀ n ci, c.env.find? n = some ci → ¬B n → ci.SuppIn fun m => ¬B m) →
                (∀ fv d, Mp.lctx.find? fv = some d → d.type.SuppIn (BFree B) ∧ d.value'.SuppIn (BFree B)) →
                ∀ f ∈ fields, f.SuppIn (BFree B) := by
            intro fields hfields B hsp hprim hdummy henvB hctxB
            exact checkConstructors.loop.WF_free hMp c.fuel.inductiveFuel rawType stats.params.size
              [] [] c Δc Mp ρp R [] henv hcl rfl (by simpa using hMp) hXp hΔ
              (by rw [hR0]; exact hR) hctxB henvB hprim hdummy
              (by rw [hR0]; exact hfreeP B hsp) nofun fields hfields
          have hloop3 : AddInductive.WF c (checkConstructors.loop stats isUnsafe idx ct.name rawType stats.params.size
              #[] #[] c.fuel.inductiveFuel) fun fields =>
              params.length = 0 → ∀ nm D b bi, ct.type = .forallE nm D b bi →
                ∀ n us ax, D = .const n us → c.env.find? n = some (.axiomInfo ax) →
                ∀ h : 0 < fields.size, fields[0] = .const n us := by
            intro fields hfields hz nm D b bi hct n us ax hD hax hpos
            have hraw : rawType = .forallE nm (.const n us) b bi := by
              have h1 := hp0 hz
              have hsz0 : stats.params = #[] := Array.eq_empty_of_size_eq_zero
                (by rw [← Array.length_toList, hpar, List.length_map, hMp.length_eq, hz])
              simp only [rawType, h1, hsz0, Expr.instantiateRev_eq_instantiate', Array.toList_empty,
                List.reverse_nil, Expr.instantiate'_nil, hct, hD]
            rw [hraw] at hfields
            exact checkConstructors.loop.WF_first hax c.fuel.inductiveFuel stats.params.size fields hfields hpos
          refine WF.bind (WF.and (WF.and hloop1 hloop2) hloop3) fun fields ⟨⟨hL, hF⟩, hFirst⟩ => ?_
          refine WF.bind (WF.liftExcept (consumeFieldAnnotations.WF c.envAt.tr henv rawType))
            fun ctype' ⟨hctEq, hCFA⟩ => ?_
          refine WF.pure ?_
          obtain ⟨Ds, ix, hRe, harRaw, hix, hsz, hresF, hchk, hKF2, hCD, hRV⟩ := hL
          have hC'eq : C' = .foralls (ps ++ Ds) (.appN (.const t.name (VLevel.params c.lparams.length))
              (VExpr.bvars params.length Ds.length ++ ix)) := by
            rw [hCeq, hRe, VExpr.foralls_append]; simp
          have hhar : declareConstructors.arity 0 ct.type = ps.length + Ds.length := by
            rw [har, hpsl, ← declareConstructors.arity_instantiateRev_fvars (xs := pfvs)]
            have : stats.params = (pfvs.map Expr.fvar).toArray := Array.toList_inj.1 (by simpa using hpar)
            rw [← this]; exact congrArg (params.length + ·) harRaw
          have hC'T : c.venv.IsType c.lparams.length [] C' := by
            by_cases hz : ps ++ Ds = []
            · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hz
              have hp0' : params = [] := List.eq_nil_of_length_eq_zero htele.length_eq.symm
              subst hp0'
              have hjl : idx < typeTr.length := by
                rw [hT.typeTr_length]; exact (List.getElem?_eq_some_iff.1 ht).1
              obtain ⟨T', hT'⟩ : ∃ T', typeTr[idx]? = some T' := ⟨_, List.getElem?_eq_getElem hjl⟩
              obtain ⟨idxT, u, -, hTty, hTdef, -, hnT, -⟩ := hT.types idx t T' ht hT'
              have hU₀ : c.lparams = c₀.lparams := hU.trans hb.lparams
              have hci := hconst idx t T' ht hT'
              have hf := VEnv.HasType.const0 hci (by
                show c.venv.IsType c.lparams.length [] T'
                rw [hU₀]; exact hTty.mono hle)
              have hlen : ix.length = idxT.length := by
                rw [hix, getElem!_pos stats.nindices idx (Array.getElem?_eq_some_iff.1 hnT).1,
                  (Array.getElem?_eq_some_iff.1 hnT).2]
              rw [hC'eq]
              simp only [List.nil_append, VExpr.foralls_nil, VExpr.bvars]
              refine VEnv.IsType.appN_of_endsInSort henv trivial ix hf (G := .foralls idxT (.sort u))
                ?_ (hlen ▸ VExpr.EndsInSort.foralls idxT) ?_
              · rw [hU₀]; simpa using hTdef.mono hle
              · have := TrExprS.wf henv.ordered (Δ := []) trivial hC'
                rw [hC'eq] at this; simpa [VExpr.bvars, VLCtx.toCtx] using this
            · cases hct : ct.type with
              | forallE =>
                rw [hct] at hC'
                cases hC' with | forallE hAT hBT _ _ => exact VEnv.IsType.forallE hAT hBT
              | _ =>
                rw [hct] at hhar; simp [declareConstructors.arity] at hhar
                exact (hz (List.append_eq_nil_iff.2 ⟨List.eq_nil_of_length_eq_zero (by omega),
                  List.eq_nil_of_length_eq_zero (by omega)⟩)).elim
          obtain ⟨Rk, hRk⟩ := hR.defeqDFC henv hΔ
          have hRkEq : Rk = R := (hR.unique' (hΔ.isUniqueCtx fun x hx => (hMp.vlam_entries x hx).2)
            (TrExprS.IsUnique.all _) hRk).symm
          subst hRkEq
          rw [hRe] at hRk
          simp only [List.length_nil, Nat.zero_add] at hRk
          obtain ⟨Vs, hVsl, hcdTr, hVsP⟩ := hCFA c.lparams Mp.vlctx Ds
            (.appN (.const t.name (VLevel.params c.lparams.length))
              (VExpr.bvars params.length Ds.length ++ ix))
            hXp.wf.tr.wf (fun x hx => (hMp.vlam_entries x hx).2) harRaw hRk
          have hVsEq : Vs = (Ds.zip rawType.domStrips).map fun p => p.1.stripN p.2 := by
            have hdl : ∀ e : Expr, e.domStrips.length = e.leadingForalls := fun e => by
              induction e <;> simp [Lean.Expr.domStrips, Expr.leadingForalls, *]
            refine List.ext_getElem? fun k => ?_
            rcases Nat.lt_or_ge k Ds.length with hk | hk
            · have hkl : k < rawType.domStrips.length := by
                have := arity_leadingForalls rawType 0
                rw [harRaw, Nat.add_zero] at this
                rw [hdl]; omega
              rw [List.getElem?_eq_getElem (hVsl ▸ hk), List.getElem?_map,
                List.getElem?_eq_getElem (l := Ds.zip rawType.domStrips) (by simp; omega),
                List.getElem_zip]
              simp only [Option.map_some, Option.some.injEq]
              have := (hVsP k Ds[k] (Vs[k]'(hVsl ▸ hk)) (List.getElem?_eq_getElem hk)
                (List.getElem?_eq_getElem (hVsl ▸ hk))).2.2
              simpa [List.getElem?_eq_getElem hkl] using this
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
          refine ⟨ps, Ds, Vs, ix, hC'eq, hC'T, hpsl, hhar, ?_, htele, hVsl, hcdTr, ?_,
            by simpa using hsz, ?_, ?_, hF, ?_, ?_⟩
          · rw [hctEq, Expr.arity_consumeFieldAnnotations', harRaw]
          · intro k D V hD hV
            have := hVsP k D V hD hV
            rw [hMp.toCtx, hstrips] at this
            exact this
          · intro k V hVk
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hVk
            simp only [List.nil_append] at hresF
            generalize hVs' : (Ds.zip rawType.domStrips).map (fun p => p.1.stripN p.2) = Vs' at hresF hVsEq
            subst hVsEq
            exact hresF k hk
          · intro hB d hd nidx hnidx C'' hC''
            have hC''eq : C'' = C' := hC''.unique (TrExprS.IsUnique.all _) hC'
            subst hC''eq
            obtain ⟨hall, hfc⟩ := hchk hB d hd
            have hdp : d.params = params := hd.params
            have hix' : ix.length = nidx := by
              rw [hix, getElem!_pos stats.nindices idx (Array.getElem?_eq_some_iff.1 hnidx).1,
                (Array.getElem?_eq_some_iff.1 hnidx).2]
            refine ⟨hC'T, ps, Ds, ix, by rw [hdp]; exact hC'eq, hhar, by rw [hdp]; exact htele,
              hix', hall, by rw [← hΔctx]; exact hfc,
              fun k D h => by
                have h' := hKF2 k D (by simpa using h)
                simp only [List.nil_append] at h'
                rw [hdp, hpsl, ← hstrips]
                exact h',
              fun m hm => ?_⟩
            rw [hpsl]
            refine hTDP m (by have := arity_leadingForalls ct.type 0; omega) fun mP ρP XP hmP hfv => ?_
            have hlfRaw : m ≤ rawType.leadingForalls := by
              have := arity_leadingForalls rawType 0
              have := arity_leadingForalls ct.type 0
              have h1 : declareConstructors.arity 0 rawType = Ds.length := harRaw
              omega
            have h1 := hCD m mP ρP XP (by simpa using hlfRaw) (by
              simp only [List.length_nil, Nat.sub_zero, hR0]
              exact hfv)
            simp only [List.length_nil, Nat.sub_zero, hR0] at h1
            exact h1
          · intro hz nm D b bi hct hDn
            have hraw : rawType = .forallE nm D b bi := by
              have h1 := hp0 hz
              have hsz0 : stats.params = #[] := Array.eq_empty_of_size_eq_zero
                (by rw [← Array.length_toList, hpar, List.length_map, hMp.length_eq, hz])
              simp only [rawType, h1, hsz0, Expr.instantiateRev_eq_instantiate', Array.toList_empty,
                List.reverse_nil, Expr.instantiate'_nil, hct]
            refine ⟨⟨b.consumeFieldAnnotations', by rw [hctEq, hraw, Expr.consumeFieldAnnotations', hDn]⟩,
              fun n us ax hD hax hpos => hFirst hz nm D b bi hct n us ax hD hax hpos⟩
          · rw [hctEq, Expr.forallsBody_consumeFieldAnnotations']
            exact hRV
        exact hwf1 cd hcd
      obtain ⟨C₀, hC₀⟩ := hCex
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hchk0, hfree0, hfirst0, hrv0⟩ := hrun C₀ hC₀
      refine ⟨hchk0, ⟨⟨C₀, hC₀⟩, fun C' hC' => ?_, hfree0, hfirst0, hrv0⟩⟩
      obtain ⟨ps, Ds, Vs, ix, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -, -⟩ := hrun C' hC'
      exact ⟨ps, Ds, Vs, ix, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    obtain ⟨k₁, hk₁, pfvs, hMp, hpar⟩ := hT.paramsCtx
    exact ⟨(key k₁ hk₁ pfvs hMp hpar).1, fun k₁' hk₁' pfvs' hMp' hpar' => (key k₁' hk₁' pfvs' hMp' hpar').2⟩
  have hbind : (do
      let ctype ← forIn [:stats.params.size] ct.type fun j ctype => do
        let .forallE _ dom body _ := ctype
          | throw <| .other s!"invalid return type for '{ct.name}'"
        let param := stats.params[j]!
        unless ← isDefEq (dom.instantiateRevRange 0 j stats.params) (← getType param) do
          throw <| .other s!"arg #{j + 1} of '{ct.name}' does not match inductive datatype parameters"
        pure (.yield body)
      let rawType := ctype.instantiateRev stats.params
      let fields ← checkConstructors.loop stats isUnsafe idx ct.name rawType stats.params.size
        #[] #[] (← readThe Context).fuel.inductiveFuel
      let ctype ← liftM (consumeFieldAnnotations c.env rawType)
      k ctype fields) =
      (stepM >>= fun cd => k cd.type cd.fields) := by
    simp [stepM, bind_assoc]
  rw [hbind]
  exact WF.bind hstep fun cd ⟨h1, h2⟩ => hk cd.type cd.fields h1 h2

theorem WF.getEnv [VEnv.Injective] {c : VContext} :
    AddInductive.WF c (liftM TypeChecker.getEnv : M Environment) (· = c.env) := by
  refine WF.liftTC ?_
  have := TypeChecker.M.WF.getEnv (c := c.tc) (s := {}) (f := fun e => (Pure.pure e : TypeChecker.M _))
    (Q := fun a _ => a = c.env) (TypeChecker.M.WF.pure rfl)
  simpa using this

/-- `checkConstructors`, in the checking environment. -/
theorem checkConstructors.WF [VEnv.Injective] {c₀ c₁ c : VContext} {nparams : Nat} {types : List InductiveType}
    {stats params level typeTr} (hT : TypesData c₀ nparams types stats c₁ params level typeTr)
    (hc : c.mlctx = c₁.mlctx) (hU : c.lparams = c₁.lparams) (hle : c₀.venv ≤ c.venv)
    (hconst : ∀ (j : Nat) (t : InductiveType) (T' : VExpr), types[j]? = some t →
      typeTr[j]? = some T' → c.venv.constants t.name = some ⟨c.lparams.length, T'⟩)
    (hUs : c.lparams.Nodup) (hcl : ConstMap.Closed c.env.constants) {isUnsafe : Bool} :
    AddInductive.WF c (checkConstructors types.toArray stats isUnsafe) fun stats' =>
      stats' = { stats with ctors := stats'.ctors } ∧
      CtorDataFor c₁ c params types stats' ∧
      (BlockFresh c₀.venv c.venv types →
        ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
        ∀ (j : Nat) (t : InductiveType), types[j]? = some t → ∀ ct ∈ t.ctors, ∀ nidx,
          stats.nindices[j]? = some nidx →
          CtorChecked c.venv c.lparams d t nidx ct) ∧
      ∀ (j : Nat) (t : InductiveType), types[j]? = some t → ∀ ct ∈ t.ctors,
        ∃ C', TrExprS c.venv c.lparams [] ct.type C' := by
  unfold checkConstructors
  refine WF.bind WF.getEnv fun env henv => ?_
  subst henv
  let IOut : Nat → Array (Array CtorData) → Prop := fun n allCtors =>
    List.Forall₂ (fun (cs : Array CtorData) (p : InductiveType × Nat) =>
      List.Forall₂ (fun ct cd =>
        ∀ k₁ hk₁ pfvs, (c₁.mlctx.dropN k₁ hk₁).IsTele pfvs params →
          stats.params.toList = pfvs.map .fvar →
          CtorDataOK c (c₁.mlctx.dropN k₁ hk₁) pfvs params stats p.2 p.1 ct cd)
        p.1.ctors cs.toList)
      allCtors.toList (types.zipIdx.take n) ∧
    ∀ j (hj : j < n) (hjt : j < types.length),
      ∀ ct ∈ types[j].ctors,
        (BlockFresh c₀.venv c.venv types →
          ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
          ∀ nidx, stats.nindices[j]? = some nidx →
            CtorChecked c.venv c.lparams d types[j] nidx ct) ∧
        ∃ C', TrExprS c.venv c.lparams [] ct.type C'
  refine WF.bind (WF.forIn'_range_acc IOut (s₀ := #[]) ⟨.nil, fun _ h => by omega⟩ fun idx hidx allCtors ⟨hAll, hChk⟩ => ?_)
    fun allCtors ⟨hAll, hChk⟩ => WF.pure ?_
  · have hidx' : idx < types.length := by simpa [Membership.mem] using hidx.2.1
    have ht : types[idx]? = some types[idx] := List.getElem?_eq_getElem hidx'
    let IIn : Nat → NameSet × Array CtorData → Prop := fun m st =>
      List.Forall₂ (fun ct cd =>
        (BlockFresh c₀.venv c.venv types →
          ∀ d, Compat c.lparams params level isUnsafe types stats.nindices d →
          ∀ nidx, stats.nindices[idx]? = some nidx →
            CtorChecked c.venv c.lparams d types[idx] nidx ct) ∧
        (∀ k₁ hk₁ pfvs, (c₁.mlctx.dropN k₁ hk₁).IsTele pfvs params →
          stats.params.toList = pfvs.map .fvar →
          CtorDataOK c (c₁.mlctx.dropN k₁ hk₁) pfvs params stats idx types[idx] ct cd))
        (types[idx].ctors.take m) st.2.toList
    refine WF.bind (WF.forIn_list_acc IIn (s₀ := ({}, #[])) .nil fun m hm st hSt => ?_)
      fun st hSt => WF.pure ⟨allCtors.push st.2, rfl, ?_, ?_⟩
    · dsimp only
      simp only [List.getElem_toArray]
      by_cases hdup : st.1.contains types[idx].ctors[m].name = true
      · simp only [hdup, ↓reduceIte]
        exact WF.bind (Q := fun _ => False) .throw fun _ h => h.elim
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        refine checkCtor.WF (k := fun ctype fields =>
          pure (ForInStep.yield (st.1.insert types[idx].ctors[m].name,
            st.2.push { type := ctype, fields })))
          hT hc hU hle hconst hUs hcl ht types[idx].ctors[m] fun ctype fields h1 h2 => ?_
        refine WF.pure ⟨(st.1.insert types[idx].ctors[m].name,
          st.2.push { type := ctype, fields }), rfl, ?_⟩
        dsimp only [IIn]
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm), Option.toList_some,
          Array.toList_push]
        exact (Lean4Lean.List.Forall₂.append_of_left (Lean4Lean.List.Forall₂.length_eq hSt)).2
          ⟨hSt, .cons ⟨h1, h2⟩ .nil⟩
    · rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hidx'), Option.toList_some,
        Array.toList_push]
      simp only [List.getElem_zipIdx, Nat.zero_add]
      dsimp only [IIn] at hSt
      rw [List.getElem_toArray, List.take_length] at hSt
      exact (Lean4Lean.List.Forall₂.append_of_left (Lean4Lean.List.Forall₂.length_eq hAll)).2
        ⟨hAll, .cons (Lean4Lean.List.Forall₂.imp (fun _ _ h => h.2) hSt) .nil⟩
    · intro j hj hjt ct hct
      rcases Nat.lt_or_ge j idx with hlt | hge
      · exact hChk j hlt hjt ct hct
      · obtain rfl : j = idx := by omega
        dsimp only [IIn] at hSt
        rw [List.getElem_toArray, List.take_length] at hSt
        obtain ⟨cd, _, h1, h2⟩ := Lean4Lean.List.Forall₂.forall_exists_l hSt ct hct
        obtain ⟨k₁, hk₁, pfvs, hMp, hpar⟩ := hT.paramsCtx
        exact ⟨h1, (h2 k₁ hk₁ pfvs hMp hpar).ctorTr⟩
  · rw [List.take_of_length_le (by simp)] at hAll
    refine ⟨rfl, fun k₁ hk₁ pfvs hMp hpar => ?_, fun hB d hd j t ht ct hct nidx hnidx => ?_,
      fun j t ht ct hct => ?_⟩
    · exact Lean4Lean.List.Forall₂.imp (fun cs p h =>
        Lean4Lean.List.Forall₂.imp (fun ct cd hcd =>
          let x := hcd k₁ hk₁ pfvs hMp hpar
          ⟨x.ctorTr, x.spec, x.free, x.first, x.resValid⟩) h) hAll
    · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ht
      exact (hChk j (by simpa using hj) hj ct hct).1 hB d hd nidx hnidx
    · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ht
      exact (hChk j (by simpa using hj) hj ct hct).2

theorem isKTarget.loop_iff (stats : InductiveStats) : ∀ (e : Expr) (i : Nat),
    i ≤ stats.params.size →
    (isKTarget.loop stats i e = true ↔ declareConstructors.arity i e ≤ stats.params.size)
  | .forallE _ _ b _, i, hi => by
    simp only [isKTarget.loop, declareConstructors.arity, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : i < stats.params.size
    · rw [isKTarget.loop_iff stats b (i + 1) h]; simp [h]
    · have := declareConstructors.le_arity (i + 1) b
      simp [h]; omega
  | .bvar _, _, hi | .fvar _, _, hi | .mvar _, _, hi | .sort _, _, hi | .const .., _, hi
  | .app .., _, hi | .lam .., _, hi | .letE .., _, hi | .lit _, _, hi | .mdata .., _, hi
  | .proj .., _, hi => by simp [isKTarget.loop, declareConstructors.arity, hi]

/-- `isKTarget`: whether the block is a subsingleton in `Prop`. -/
theorem isKTarget.WF [VEnv.Injective] {c₀ c : VContext} {nparams : Nat} {types : List InductiveType}
    {stats params level typeTr} (hT : TypesData c₀ nparams types stats c params level typeTr)
    {c' : VContext} (hc' : c'.lparams = c.lparams) (hle : c₀.venv ≤ c'.venv) (henv : c'.venv.WF)
    {isUnsafe : Bool}
    (hC : ∀ d, Compat c'.lparams params level isUnsafe types stats.nindices d →
      ∀ (j : Nat) (t : InductiveType), types[j]? = some t → ∀ ct ∈ t.ctors, ∀ nidx,
        stats.nindices[j]? = some nidx → CtorChecked c'.venv c'.lparams d t nidx ct) :
    AddInductive.WF c' (isKTarget stats types.toArray) fun b =>
      ∀ d, Compat c'.lparams params level isUnsafe types stats.nindices d →
        Elaborates c'.venv c'.lparams nparams level types d → (b = true ↔ d.IsKTarget) := by
  intro b hb d hd hE
  have hU₀ : c'.lparams = c₀.lparams := hc'.trans hT.base.lparams
  have hlz : stats.resultLevel.isAlwaysZero = true ↔ d.level ≈ .zero := by
    rw [hd.level]; exact ofLevel_isAlwaysZero_iff hT.resultLevel
  have hlen := Lean4Lean.List.Forall₂.length_eq hE.types
  have hnot1 : (∀ t, types ≠ [t]) → b = false → (b = true ↔ d.IsKTarget) := by
    intro hne hb'
    subst hb'
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨-, T', c', h1, -⟩
    rw [h1] at hlen
    match types, hlen with
    | [t], _ => exact hne t rfl
  rcases types with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · exact hnot1 (fun _ => nofun) (by cases hb; rfl)
  · obtain ⟨T, hT1⟩ : ∃ T, d.types = [T] := by
      match d.types, hlen with | [T], _ => exact ⟨T, rfl⟩
    have hE' := hE.types; rw [hT1] at hE'
    obtain ⟨⟨hTn, hcs⟩, -⟩ := List.forall₂_cons.1 hE'
    change (if stats.resultLevel.isAlwaysZero then
      match t.ctors with
      | [ctor] => pure (isKTarget.loop stats 0 ctor.type)
      | _ => pure false
    else pure false : M Bool) c'.toContext = .ok b at hb
    split at hb
    · rename_i hz
      have hnone : (∀ ct, t.ctors ≠ [ct]) → b = false → (b = true ↔ d.IsKTarget) := by
        intro hct hb'
        subst hb'
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨-, T', c', h1, -, h2, -⟩
        cases List.cons.inj (h1.symm.trans hT1) |>.1
        rw [h2] at hcs
        have := Lean4Lean.List.Forall₂.length_eq hcs
        match ht' : t.ctors, this with
        | [ct], _ => exact hct ct ht'
      rcases hct : t.ctors with _ | ⟨ct, _ | ⟨ct', cts⟩⟩ <;> rw [hct] at hb
      · exact hnone (fun _ h => by rw [hct] at h; cases h) (by cases hb; rfl)
      · rw [hct] at hcs
        obtain ⟨c, hc1⟩ : ∃ c, T.ctors = [c] := by
          have := Lean4Lean.List.Forall₂.length_eq hcs
          match T.ctors, this with | [c], _ => exact ⟨c, rfl⟩
        rw [hc1] at hcs
        obtain ⟨hrel, -⟩ := List.forall₂_cons.1 hcs
        cases hb
        have hpar : d.params.length = nparams := hd.params ▸ hT.nparams
        have hps : c'.venv.IsTele d.uvars [] d.params := by
          rw [hd.uvars, hd.params, hU₀]; exact hT.params_tele.mono hle
        obtain ⟨-, har, -⟩ := ctor_WF henv hd.uvars hpar hps hTn (hd.nested T (by simp [hT1])) rfl
          (hC d hd 0 t rfl ct (by simp [hct]) _ (hd.indices 0 T (by simp [hT1]))) hrel
          (fun _ h => h.2)
        have hsize : stats.params.size = nparams := params_size hT
        rw [isKTarget.loop_iff stats _ 0 (Nat.zero_le _), har, hsize]
        constructor
        · intro h
          exact ⟨hlz.1 hz, T, c, hT1, hd.aux, hc1, List.eq_nil_of_length_eq_zero (by omega)⟩
        · rintro ⟨-, T', c', h1, -, h2, h3⟩
          cases List.cons.inj (h1.symm.trans hT1) |>.1
          cases List.cons.inj (h2.symm.trans hc1) |>.1
          simp [h3]
      · exact hnone (fun _ h => by rw [hct] at h; cases h) (by cases hb; rfl)
    · rename_i hz
      cases hb
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => hz (hlz.2 h.1)
  · exact hnot1 (fun _ => nofun) (by cases hb; rfl)

theorem Expr.eqv'_fvar_r {a : Expr} {fv} (h : a.eqv' (.fvar fv) = true) : a = .fvar fv := by
  cases a <;> simp [Expr.eqv'] at h
  subst h; rfl

theorem isLargeEliminator.loop.WF [VEnv.Injective] {venv : VEnv} {Us : List Name}
    {Mp : MLCtx} {pfvs : List FVarId} {params Vs indices : List VExpr} {fields : List VField}
    {n : Name} (hMp : Mp.IsTele pfvs params) (hVs : Vs.length = fields.length)
    (hlvl : ∀ (k : Nat) (V : VExpr) (f : VField), Vs[k]? = some V → fields[k]? = some f → ∀ u,
      venv.HasType Us.length ((Vs.take k).reverse ++ params.reverse) V (.sort u) →
      (u ≈ .zero ↔ f.level ≈ .zero)) :
    ∀ fuel t (fvs : List FVarId) toCheck (c : VContext) (mk : MLCtx) (ρ : Lift),
      c.lparams = Us → c.venv = venv → c.venv.WF → ConstMap.Closed c.env.constants →
      fvs.length ≤ Vs.length →
      mk.IsTele (pfvs ++ fvs) (params ++ Vs.take fvs.length) →
      Ext mk c ρ →
      declareConstructors.arity 0 t = Vs.length - fvs.length →
      TrExprS c.venv Us mk.vlctx (t.instantiateRev (fvs.map .fvar).toArray)
        (.foralls (Vs.drop fvs.length)
          (.appN (.const n (VLevel.params Us.length)) (VExpr.bvars params.length Vs.length ++ indices))) →
      (∀ k f fv, k < fvs.length → fields[k]? = some f → ¬f.level ≈ .zero → fvs[k]? = some fv →
        .fvar fv ∈ toCheck) →
      AddInductive.WF c (isLargeEliminator.loop t (fvs.map .fvar).toArray toCheck fuel) fun b => b = true →
        ∀ k f, fields[k]? = some f → ¬f.level ≈ .zero →
          .bvar (fields.length - 1 - k) ∈ indices := by
  intro fuel
  induction fuel with
  | zero => intros; rw [isLargeEliminator.loop.eq_1]; exact .throw
  | succ fuel ih =>
  intro t fvs toCheck c mk ρ hU hV henv hcl hle hmkT X har hR htc
  subst hU
  have hΔk : mk.vlctx.WF c.venv c.lparams.length := X.wf.tr.wf
  have hcl_fvs : ∀ a ∈ (fvs.map Expr.fvar).toArray, a.looseBVarRange' = 0 := by
    simp [Expr.looseBVarRange']
  by_cases hfa : ∃ name dom body bi, t = .forallE name dom body bi
  · obtain ⟨name, dom, body, bi, rfl⟩ := hfa
    have hlt : fvs.length < Vs.length := by
      simp only [declareConstructors.arity, declareConstructors.arity_succ] at har; omega
    rw [List.drop_eq_getElem_cons hlt, VExpr.foralls_cons,
      Expr.instantiateRev_forallE hcl_fvs] at hR
    cases hR with | forallE hAT hBT hA hB' =>
    rw [isLargeEliminator.loop.eq_2]
    let domI := dom.instantiateRev (fvs.map .fvar).toArray
    have htyb := X.trExprS hA
    have htyTb := X.isType hAT
    refine WF.withLocalDecl htyb htyTb ?_
    have X' := X.push (name := name) (bi := bi) hA hAT
    have X'' := X.skip (name := name) (bi := bi) htyb htyTb
    refine WF.bind (X''.ensureType hcl hA) fun s ⟨e', he', u, u', hs, hu, hty'⟩ => ?_
    subst hs
    have hdu : c.venv.HasType c.lparams.length mk.vlctx.toCtx Vs[fvs.length] (.sort u') := by
      have h3 := he'.uniq henv (.refl henv.ordered hΔk) hA
      exact hty'.defeqU_l henv hΔk.toCtx h3
    have hctx : mk.vlctx.toCtx = (Vs.take fvs.length).reverse ++ params.reverse := by
      rw [hmkT.toCtx, List.reverse_append]
    have hiff (f) (hf : fields[fvs.length]? = some f) : u' ≈ .zero ↔ f.level ≈ .zero :=
      hlvl fvs.length Vs[fvs.length] f (List.getElem?_eq_getElem hlt) hf u' (hV ▸ hctx ▸ hdu)
    have hR' : TrExprS c.venv c.lparams
        (MLCtx.vlam ⟨c.ngen.curr⟩ name domI Vs[fvs.length] bi mk).vlctx
        (body.instantiateRev ((fvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray)
        (.foralls (Vs.drop (fvs.length + 1)) (.appN (.const n (VLevel.params c.lparams.length))
          (VExpr.bvars params.length Vs.length ++ indices))) := by
      have e : ((fvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray =
          (fvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) := by simp
      rw [e, ← Expr.instantiateRev_push_body hcl_fvs rfl, Lean.Expr.instantiate1_eq]
      exact hB'.inst_fvar henv.ordered X'.wf.tr.wf
    have hmkT' : (MLCtx.vlam ⟨c.ngen.curr⟩ name domI Vs[fvs.length] bi mk).IsTele
        (pfvs ++ (fvs ++ [FVarId.mk c.ngen.curr]))
        (params ++ Vs.take (fvs ++ [FVarId.mk c.ngen.curr]).length) := by
      rw [List.length_append, List.length_singleton, List.take_add_one,
        List.getElem?_eq_getElem hlt, Option.toList_some, ← List.append_assoc, ← List.append_assoc]
      exact hmkT.vlam
    have harr : (fvs.map Expr.fvar).toArray.push (.fvar ⟨c.ngen.curr⟩) =
        ((fvs ++ [FVarId.mk c.ngen.curr]).map Expr.fvar).toArray := by simp
    have cont (toCheck' : Array Expr) (hsup : ∀ x ∈ toCheck, x ∈ toCheck')
        (hnew : ∀ f, fields[fvs.length]? = some f → ¬f.level ≈ .zero →
          .fvar ⟨c.ngen.curr⟩ ∈ toCheck') :
        AddInductive.WF (c.push name domI (Vs[fvs.length].lift' ρ) bi htyb htyTb)
          (isLargeEliminator.loop body ((fvs.map .fvar).toArray.push (.fvar ⟨c.ngen.curr⟩))
            toCheck' fuel) fun b => b = true →
          ∀ k f, fields[k]? = some f → ¬f.level ≈ .zero →
            .bvar (fields.length - 1 - k) ∈ indices := by
      rw [harr]
      refine ih body (fvs ++ [FVarId.mk c.ngen.curr]) toCheck'
        (c.push name domI (Vs[fvs.length].lift' ρ) bi htyb htyTb) _ _ rfl hV henv hcl (by simp; omega)
        hmkT' X' (by simp only [declareConstructors.arity, declareConstructors.arity_succ] at har; simp; omega)
        (by rw [List.length_append, List.length_singleton]; exact hR') fun k f fv hk hf hnz hfv' => ?_
      rcases Nat.lt_or_ge k fvs.length with hlt' | hge'
      · rw [List.getElem?_append_left hlt'] at hfv'
        exact hsup _ (htc k f fv hlt' hf hnz hfv')
      · obtain rfl : k = fvs.length := by simp at hk; omega
        rw [List.getElem?_append_right (Nat.le_refl _)] at hfv'
        simp at hfv'; subst hfv'
        exact hnew f hf hnz
    dsimp only
    by_cases hz : (!(Expr.sort u).sortLevel!.isAlwaysZero) = true
    · rw [if_pos hz]
      exact cont _ (fun x hx => Array.mem_push_of_mem _ hx) fun _ _ _ => Array.mem_push_self
    · rw [if_neg hz]
      refine cont toCheck (fun _ h => h) fun f hf hnz => absurd ((hiff f hf).1 ?_) hnz
      simp only [Expr.sortLevel!, Bool.not_eq_true', Bool.not_eq_false] at hz
      exact (ofLevel_isAlwaysZero_iff hu).1 hz
  · rw [isLargeEliminator.loop.eq_3 _ _ _ _ fun name dom body bi h => hfa ⟨name, dom, body, bi, h⟩]
    refine WF.pure fun hb k f hf hnz => ?_
    have hai : declareConstructors.arity 0 t = 0 := by
      cases t with
      | forallE => exact (hfa ⟨_, _, _, _, rfl⟩).elim
      | _ => simp [declareConstructors.arity]
    have hfl : fvs.length = Vs.length := by omega
    rw [hfl, List.drop_length, VExpr.foralls_nil] at hR
    have hk : k < Vs.length := by rw [hVs]; exact (List.getElem?_eq_some_iff.1 hf).1
    have hkf : k < fvs.length := by omega
    have hmem := htc k f fvs[k] hkf hf hnz (List.getElem?_eq_getElem hkf)
    rw [Array.all_eq_true'] at hb
    have hcont := hb _ hmem
    rw [Array.contains_eq_any_beq, Array.any_eq_true'] at hcont
    obtain ⟨arg, harg, heqv⟩ := hcont
    have harg' : arg = .fvar fvs[k] := Expr.eqv'_fvar (by rw [← Expr.eqv_eq]; exact heqv)
    subst harg'
    generalize htI : t.instantiateRev (fvs.map .fvar).toArray = tI at hR harg
    rw [← Expr.mkAppList_getAppArgsList tI] at hR
    obtain ⟨F', as', heq, -, has⟩ := TrExprS.mkAppList_inv hR
    rw [Expr.getAppArgs_eq, List.mem_toArray] at harg
    obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem harg
    obtain ⟨a', ha', htr⟩ := List.Forall₂.getElem?_l has (List.getElem?_eq_getElem hm)
    rw [hmeq] at htr
    cases htr with | fvar hfd =>
    have hpos : mk.vlctx.fvars[Vs.length - 1 - k]? = some fvs[k] := by
      rw [hmkT.fvars, List.reverse_append, List.getElem?_append_left (by simp; omega),
        List.getElem?_reverse (by omega), show fvs.length - 1 - (Vs.length - 1 - k) = k by omega]
      exact List.getElem?_eq_getElem hkf
    obtain ⟨_, hfd'⟩ := VLCtx.find?_fvar_index hΔk.fvwf hmkT.vlam_entries hpos
    rw [hfd'] at hfd; cases hfd
    have := congrArg VExpr.appArgs heq
    simp only [VExpr.appArgs_appN, VExpr.appArgs, List.nil_append] at this
    have hin : VExpr.bvar (Vs.length - 1 - k) ∈ VExpr.bvars params.length Vs.length ++ indices := by
      rw [this]; exact List.mem_append_right _ (List.mem_of_getElem? ha')
    rw [← hVs]
    rcases List.mem_append.1 hin with h | h
    · simp [VExpr.bvars] at h; omega
    · exact h

/-- `isLargeEliminator`: when it answers yes, the block may eliminate into every sort. -/
theorem isLargeEliminator.WF [VEnv.Injective] {c₀ c : VContext} {nparams : Nat} {types : List InductiveType}
    {stats params level typeTr} (hT : TypesData c₀ nparams types stats c params level typeTr)
    {c' : VContext} (hc'm : c'.mlctx = c.mlctx) (hc' : c'.lparams = c.lparams)
    (hle : c₀.venv ≤ c'.venv) (henv : c'.venv.WF) (hcl : ConstMap.Closed c'.env.constants)
    {isUnsafe : Bool}
    (hCD : CtorDataFor c c' params types stats)
    (hC : ∀ d, Compat c'.lparams params level isUnsafe types stats.nindices d →
      ∀ (j : Nat) (t : InductiveType), types[j]? = some t → ∀ ct ∈ t.ctors, ∀ nidx,
        stats.nindices[j]? = some nidx → CtorChecked c'.venv c'.lparams d t nidx ct) :
    AddInductive.WF c' (isLargeEliminator stats types.toArray) fun b => b = true →
      ∀ d, Compat c'.lparams params level isUnsafe types stats.nindices d →
        Elaborates c'.venv c'.lparams nparams level types d → d.LargeElimOK := by
  have hU₀ : c'.lparams = c₀.lparams := hc'.trans hT.base.lparams
  cases hnz : stats.isNotZero
  case true =>
    intro b hb hbt d hd _
    have := (ofLevel_isNeverZero_iff hT.resultLevel).1 (hT.isNotZero ▸ hnz)
    exact .inl (hd.level ▸ this)
  intro b hb hbt d hd hE
  have hlen := Lean4Lean.List.Forall₂.length_eq hE.types
  rcases types with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · have : isLargeEliminator stats [].toArray = pure false := by
      show (if stats.isNotZero then pure true else _) = _; rw [hnz]; rfl
    rw [this] at hb; cases hb; cases hbt
  · obtain ⟨T, hT1⟩ : ∃ T, d.types = [T] := by
      match d.types, hlen with | [T], _ => exact ⟨T, rfl⟩
    have hE' := hE.types; rw [hT1] at hE'
    obtain ⟨⟨hTn, hcs⟩, -⟩ := List.forall₂_cons.1 hE'
    have : isLargeEliminator stats [t].toArray = (match t.ctors with
        | [] => pure true
        | [_] => do
          isLargeEliminator.loop stats.ctors[0]![0]!.type #[] #[] (← readThe Context).fuel.inductiveFuel
        | _ => pure false) := by
      show (if stats.isNotZero then pure true else _) = _; rw [hnz]; rfl
    rw [this] at hb
    rcases hct : t.ctors with _ | ⟨ct, _ | ⟨ct', cts⟩⟩ <;> rw [hct] at hb hcs
    · have : T.ctors = [] := by
        have := Lean4Lean.List.Forall₂.length_eq hcs; exact List.eq_nil_of_length_eq_zero this.symm
      exact .inr ⟨T, hT1, hd.aux, .inl this⟩
    · obtain ⟨cv, hc1⟩ : ∃ cv, T.ctors = [cv] := by
        have := Lean4Lean.List.Forall₂.length_eq hcs
        match T.ctors, this with | [cv], _ => exact ⟨cv, rfl⟩
      rw [hc1] at hcs
      obtain ⟨hrel, -⟩ := List.forall₂_cons.1 hcs
      have hpar : d.params.length = nparams := hd.params ▸ hT.nparams
      have hps : c'.venv.IsTele d.uvars [] d.params := by
        rw [hd.uvars, hd.params, hU₀]; exact hT.params_tele.mono hle
      obtain ⟨-, htr, ps, Ds, hpsl, hDs, hty, htele, hfv, hlvl, -⟩ := hrel
      obtain ⟨k₁, hk₁, pfvs, hMp, hparS⟩ := hT.paramsCtx
      have hAll := hCD k₁ hk₁ pfvs hMp hparS
      unfold CtorDataAll at hAll
      rcases hcsAll : stats.ctors.toList with _ | ⟨cs0, cssRest⟩
      · rw [hcsAll] at hAll; cases hAll
      rw [hcsAll] at hAll
      cases hAll with | cons hcs0 _ =>
      rw [hct] at hcs0
      rcases hcdAll : cs0.toList with _ | ⟨cd0, cdsRest⟩
      · rw [hcdAll] at hcs0; cases hcs0
      rw [hcdAll] at hcs0
      cases hcs0 with | cons hcd0 _ =>
      have hcdGet : stats.ctors[0]![0]! = cd0 := by
        have hs0 : 0 < stats.ctors.size := by rw [← Array.length_toList, hcsAll]; simp
        have hs1 : stats.ctors[0] = cs0 := by
          rw [← Array.getElem_toList]; simp [hcsAll]
        have hs2 : 0 < cs0.size := by rw [← Array.length_toList, hcdAll]; simp
        have hs3 : cs0[0] = cd0 := by
          rw [← Array.getElem_toList]; simp [hcdAll]
        rw [getElem!_pos stats.ctors 0 hs0, hs1, getElem!_pos cs0 0 hs2, hs3]
      rw [hcdGet] at hb
      obtain ⟨ps', Ds', Vs, ix', hC'eq, hC'T, hps'l, -, harCd, htele', hVsl, hcdTr, hVsP, -, -⟩ :=
        hcd0.spec _ htr
      have hsame : ps = ps' ∧ Ds = Ds' ∧ cv.indices = ix' := by
        have heq := hC'eq.symm.trans hty
        obtain ⟨happ, hbody⟩ := VExpr.foralls_inj'
          (fun _ _ => VExpr.appN_const_ne_forallE)
          (fun _ _ => VExpr.appN_const_ne_forallE) heq
        have hpsEq : ps'.length = ps.length := by rw [hps'l, hpsl, hT.nparams]
        obtain ⟨hpsE, hDsE⟩ := List.append_inj happ hpsEq
        have hargs := congrArg VExpr.appArgs hbody
        simp only [VExpr.appArgs_appN, VExpr.appArgs, List.nil_append, hT.nparams, hDsE] at hargs
        exact ⟨hpsE.symm, hDsE.symm, (List.append_cancel_left hargs).symm⟩
      rcases hsame with ⟨rfl, rfl, rfl⟩
      obtain ⟨ρp, Xp⟩ := AddInductive.Ext.dropN c' k₁ (hc'm ▸ hk₁)
      have hXp : Ext (c.mlctx.dropN k₁ hk₁) c' ρp := by
        have e : c'.mlctx.dropN k₁ (hc'm ▸ hk₁) = c.mlctx.dropN k₁ hk₁ := MLCtx.dropN_of_eq hc'm _ _
        rwa [e] at Xp
      have hParamsWF : OnCtx params.reverse (c'.venv.IsType c'.lparams.length) := by
        rw [← hMp.toCtx]; exact hXp.wf.tr.wf.toCtx
      have hParamsDef : c'.venv.IsDefEqCtx c'.lparams.length [] params.reverse ps.reverse := by
        have h1 : c'.venv.IsDefEqCtx c'.lparams.length [] ps.reverse params.reverse := by
          simpa using VEnv.TeleDefEq.defeqCtx henv htele' .zero trivial (hMp.isTele hXp.wf)
        exact h1.symm henv.ordered
      have hDsT : ∀ k (hk : k < Ds.length),
          c'.venv.IsType c'.lparams.length ((Ds.take k).reverse ++ ps.reverse) Ds[k] := by
        have h1 : c'.venv.IsType c'.lparams.length ps.reverse (.foralls Ds
            (.appN (.const t.name (VLevel.params c'.lparams.length))
              (VExpr.bvars params.length Ds.length ++ cv.indices))) := by
          rw [hC'eq, VExpr.foralls_append] at hC'T
          have go : ∀ (As : List VExpr) (Γ : List VExpr) (B : VExpr),
              c'.venv.IsType c'.lparams.length Γ (.foralls As B) →
              c'.venv.IsType c'.lparams.length (As.reverse ++ Γ) B := by
            intro As
            induction As with
            | nil => intro _ _ h; exact h
            | cons A As ih =>
              intro Γ B h
              have := (h.forallE_inv henv.ordered).2
              simpa [List.append_assoc] using ih (A :: Γ) B this
          simpa using go ps [] _ hC'T
        have go : ∀ (As : List VExpr) (Γ : List VExpr) (B : VExpr),
            c'.venv.IsType c'.lparams.length Γ (.foralls As B) →
            ∀ k (hk : k < As.length),
              c'.venv.IsType c'.lparams.length ((As.take k).reverse ++ Γ) As[k] := by
          intro As
          induction As with
          | nil => intro _ _ _ _ hk; cases hk
          | cons A As ih =>
            intro Γ B h k hk
            obtain ⟨hAT, hBT⟩ := h.forallE_inv henv.ordered
            cases k with
            | zero => simpa using hAT
            | succ k => simpa [List.append_assoc] using ih (A :: Γ) B hBT k (by simpa using hk)
        exact go Ds ps.reverse _ h1
      have hCtxStep : ∀ k, k ≤ Ds.length →
          OnCtx ((Vs.take k).reverse ++ params.reverse) (c'.venv.IsType c'.lparams.length) ∧
          c'.venv.IsDefEqCtx c'.lparams.length []
            ((Vs.take k).reverse ++ params.reverse) ((Ds.take k).reverse ++ ps.reverse) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨hParamsWF, hParamsDef⟩
        | succ k ih =>
          intro hk
          obtain ⟨hWFk, hDefk⟩ := ih (by omega)
          have hlt : k < Ds.length := by omega
          have hVk : Vs[k]? = some (Vs[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
          have hDk : Ds[k]? = some Ds[k] := List.getElem?_eq_getElem hlt
          have hdef := (hVsP k Ds[k] (Vs[k]'(by omega)) hDk hVk).1
          obtain ⟨u, hDu⟩ := hDsT k hlt
          have hDu' : c'.venv.HasType c'.lparams.length
              ((Vs.take k).reverse ++ params.reverse) Ds[k] (.sort u) :=
            hDu.defeqDFC henv.ordered (hDefk.symm henv.ordered)
          have hDV := hdef.of_l henv hWFk hDu'
          rw [List.take_add_one, List.take_add_one, hVk, hDk]
          simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.cons_append]
          exact ⟨⟨hWFk, u, hDV.hasType.2⟩, .succ hDefk hDV.symm⟩
      have hlvlV : ∀ (k : Nat) (V : VExpr) (f : VField), Vs[k]? = some V → cv.fields[k]? = some f →
          ∀ u, c'.venv.HasType c'.lparams.length ((Vs.take k).reverse ++ params.reverse) V (.sort u) →
            (u ≈ .zero ↔ f.level ≈ .zero) := by
        intro k V f hVk hfk u hVu
        have hk : k < Ds.length := by
          have := (List.getElem?_eq_some_iff.1 hVk).1; omega
        have hDk : Ds[k]? = some Ds[k] := List.getElem?_eq_getElem hk
        have hdef := (hVsP k Ds[k] V hDk hVk).1
        obtain ⟨hWFk, hDefk⟩ := hCtxStep k (Nat.le_of_lt hk)
        have hDu : c'.venv.HasType c'.lparams.length ((Ds.take k).reverse ++ ps.reverse) Ds[k] (.sort u) :=
          (hVu.defeqU_l henv hWFk hdef.symm).defeqDFC henv.ordered hDefk
        exact hlvl k Ds[k] f hDk hfk u hDu
      refine .inr ⟨T, hT1, hd.aux, .inr ⟨cv, hc1, ?_⟩⟩
      have key : AddInductive.WF c' (do
          let x ← readThe Context
          isLargeEliminator.loop cd0.type #[] #[] x.fuel.inductiveFuel) fun b => b = true →
            ∀ k f, cv.fields[k]? = some f → ¬f.level ≈ .zero →
              .bvar (cv.fields.length - 1 - k) ∈ cv.indices := by
        refine WF.bind WF.read fun _ hr => ?_; subst hr
        exact isLargeEliminator.loop.WF hMp (hVsl.trans hDs) hlvlV _ cd0.type [] #[] c' _ _ rfl rfl
          henv hcl (Nat.zero_le _) (by simpa using hMp) hXp (by simpa [hVsl] using harCd)
          (by simpa [Expr.instantiateRev_eq_instantiate', hVsl] using hcdTr) nofun
      exact fun k f hf => key b hb hbt k f (by rwa [← List.getOpt_eq_getElem?])
    · cases hb; cases hbt
  · have : isLargeEliminator stats (t :: t' :: ts).toArray = pure false := by
      show (if stats.isNotZero then pure true else _) = _; rw [hnz]; rfl
    rw [this] at hb; cases hb; cases hbt

theorem getElimLevel.loop_eq {lparams : List Name} :
    ∀ {fuel : Nat} {u : Name} {i : Nat} {l : Level},
      getElimLevel.loop lparams u i fuel = .ok l → ∃ u, l = .param u ∧ u ∉ lparams
  | fuel + 1, u, i, l, h => by
    unfold getElimLevel.loop at h
    split at h
    · exact getElimLevel.loop_eq h
    · rename_i hu; cases h; exact ⟨u, rfl, fun hm => hu (List.elem_eq_true_of_mem hm)⟩

/-- `getElimLevel`: the recursor's motive gets a fresh level parameter only when the block may
eliminate into every sort, searching `u`, `u_1`, `u_2`, … for a name not among the level
parameters. -/
theorem getElimLevel.WF [VEnv.Injective] {c₀ c : VContext} {nparams : Nat} {types : List InductiveType}
    {stats params level typeTr} (hT : TypesData c₀ nparams types stats c params level typeTr)
    {c' : VContext} (hc'm : c'.mlctx = c.mlctx) (hc' : c'.lparams = c.lparams)
    (hle : c₀.venv ≤ c'.venv) (henv : c'.venv.WF) (hcl : ConstMap.Closed c'.env.constants)
    {isUnsafe : Bool}
    (hCD : CtorDataFor c c' params types stats)
    (hC : ∀ d, Compat c'.lparams params level isUnsafe types stats.nindices d →
      ∀ (j : Nat) (t : InductiveType), types[j]? = some t → ∀ ct ∈ t.ctors, ∀ nidx,
        stats.nindices[j]? = some nidx → CtorChecked c'.venv c'.lparams d t nidx ct) :
    WF c' (getElimLevel stats types.toArray) fun l =>
      (l ≠ .zero → ∀ d, Compat c'.lparams params level isUnsafe types stats.nindices d →
        Elaborates c'.venv c'.lparams nparams level types d → d.LargeElimOK) ∧
      (l = .zero ∨ ∃ u, l = .param u ∧ u ∉ c'.lparams) := by
  unfold getElimLevel
  refine WF.bind (isLargeEliminator.WF hT hc'm hc' hle henv hcl hCD hC) fun b hb => ?_
  cases b
  · exact WF.pure ⟨fun h => absurd rfl h, .inl rfl⟩
  · intro l h
    obtain ⟨u, rfl, hu⟩ := getElimLevel.loop_eq h
    exact ⟨fun _ => hb rfl, .inr ⟨u, rfl, hu⟩⟩

end AddInductive
end Lean4Lean
