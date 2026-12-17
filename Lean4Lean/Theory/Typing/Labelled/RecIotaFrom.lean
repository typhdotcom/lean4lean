import Lean4Lean.Theory.Typing.Labelled.RecIota
import Lean4Lean.Theory.Typing.Labelled.LamInv

/-! # One-path curried shapes

The building blocks of the iota rules' right-to-left half (`RecIotaSound`): a curried shape with
one entry per level, labelled and fed by given arguments and inputs (`onePath`); a constructor
applied to arguments with typed approximants has the constructor shape at those approximants
(`ctorApp_interp`), and every approximant of it is below one (`ctorApp_le`); the slots of an
admissible stage read in a sub-telescope (`Adm.slot_at`, `dom_of_lift`), at the iota rule's
binders (`iota_ctor_dom`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## One-path curried shapes -/

/-- A curried shape along the telescope `Rs` after the arguments `pre`, with one entry per level,
labelled and fed by `es`, ending in `leaf`. Inputs are lifted to the level below. -/
def onePath : List VExpr → List VExpr → List (VExpr × TShape) → TShape → TShape
  | R :: Rs, pre, (a, x) :: es, leaf =>
    let c := onePath Rs (pre ++ [a]) es leaf
    Shape.T (n := c.1 + 1) (.lam (R.subst (Subst.dflt.consList pre)) [⟨a, x.2.lift c.1, c.2⟩])
  | _, _, _, leaf => leaf

/-- The entries along the path. -/
def onePathEnts : List VExpr → List VExpr → List (VExpr × TShape) → TShape → List (Entry TShape)
  | _ :: Rs, pre, (a, x) :: es, leaf =>
    let c := onePath Rs (pre ++ [a]) es leaf
    ⟨a, (x.2.lift c.1).T, c⟩ :: onePathEnts Rs (pre ++ [a]) es leaf
  | _, _, _, _ => []

theorem onePath_level : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    leaf.1 ≤ (onePath Rs pre es leaf).1
  | [], _, _, _ => Nat.le_refl _
  | _ :: _, _, [], _ => Nat.le_refl _
  | _ :: Rs, pre, (a, _) :: es, leaf =>
    Nat.le_succ_of_le (onePath_level Rs (pre ++ [a]) es leaf)

theorem onePath_follow : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape)
    (path : List Nat) (out : List (Entry TShape)),
    (onePath Rs pre es leaf).follow path = some out →
      (out.take (onePathEnts Rs pre es leaf).length) <+: onePathEnts Rs pre es leaf
  | [], _, _, _, _, out, _ => by simp [onePathEnts]
  | _ :: _, _, [], _, _, out, _ => by simp [onePathEnts]
  | _ :: Rs, pre, (a, x) :: es, leaf, [], out, h => by
    cases h; simp
  | R :: Rs, pre, (a, x) :: es, leaf, i :: is, out, h => by
    cases i with
    | succ i => simp [onePath, TShape.follow, TShape.entries, Shape.graph] at h
    | zero =>
      simp only [onePath, TShape.follow, TShape.entries, Shape.graph, List.map_cons,
        List.map_nil, List.getElem?_cons_zero] at h
      obtain ⟨out', h', rfl⟩ := Option.map_eq_some_iff.1 h
      have := onePath_follow Rs (pre ++ [a]) es leaf is out' h'
      simp only [onePathEnts, List.length_cons, List.take_succ_cons]
      exact List.prefix_cons_inj _ |>.2 this

theorem onePathEnts_length : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    es.length = Rs.length → (onePathEnts Rs pre es leaf).length = Rs.length
  | [], _, [], _, _ => rfl
  | _ :: Rs, pre, (a, _) :: es, leaf, h => by
    simp only [onePathEnts, List.length_cons]
    rw [onePathEnts_length Rs (pre ++ [a]) es leaf (by simpa using h)]

theorem onePathEnts_tm : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    es.length = Rs.length → (onePathEnts Rs pre es leaf).map (·.tm) = es.map (·.1)
  | [], _, [], _, _ => rfl
  | _ :: Rs, pre, (a, _) :: es, leaf, h => by
    simp only [onePathEnts, List.map_cons]
    rw [onePathEnts_tm Rs (pre ++ [a]) es leaf (by simpa using h)]

/-- An input is its pair's shape lifted to a level at least the leaf's. -/
def LiftOf (lv : Nat) (y x : TShape) : Prop := ∃ k, lv ≤ k ∧ y = (x.2.lift k).T

theorem onePathEnts_inp : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    es.length = Rs.length →
      List.Forall₂ (fun e p => LiftOf leaf.1 e.inp p.2) (onePathEnts Rs pre es leaf) es
  | [], _, [], _, _ => .nil
  | _ :: Rs, pre, (a, _) :: es, leaf, h =>
    .cons ⟨_, onePath_level Rs (pre ++ [a]) es leaf, rfl⟩
      (onePathEnts_inp Rs (pre ++ [a]) es leaf (by simpa using h))

theorem onePathEnts_last : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    es.length = Rs.length → Rs ≠ [] → leafOut (onePathEnts Rs pre es leaf) = leaf
  | [_], pre, [(a, _)], leaf, _, _ => by simp [onePathEnts, onePath, leafOut]
  | _ :: R' :: Rs, pre, (a, _) :: p :: es, leaf, h, _ => by
    have := onePathEnts_last (R' :: Rs) (pre ++ [a]) (p :: es) leaf (by simpa using h) (by simp)
    obtain ⟨b, y⟩ := p
    simp only [onePathEnts] at this ⊢
    simpa [leafOut] using this

theorem onePath_not_bot : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    ¬ leaf.2.IsBot → ¬ (onePath Rs pre es leaf).2.IsBot
  | [], _, _, _, h => h
  | _ :: _, _, [], _, h => h
  | _ :: Rs, pre, (a, _) :: es, leaf, h => fun hb =>
    onePath_not_bot Rs (pre ++ [a]) es leaf h (hb _ (List.mem_singleton_self _))

/-- A one-path shape is well formed and curried, given labels typed along the telescope, well
formed inputs below the leaf's level, and an informative leaf. -/
theorem onePath_spec {Ts : List VExpr} (hTs : ⊢ Ts.reverse) :
    ∀ (Rs Q pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
      Q ++ Rs = Ts → es.length = Rs.length → pre.length = Q.length → ∀ {Δ}, ⊢ Δ →
      ArgsEq Δ Ts (pre ++ es.map (·.1)) (pre ++ es.map (·.1)) →
      (∀ p ∈ es, p.2.WF Δ ∧ p.2.1 ≤ leaf.1) → leaf.WF Δ → ¬ leaf.2.IsBot →
      (onePath Rs pre es leaf).WF Δ ∧
        ∀ {xs}, CurriedI (fun _ _ _ _ => True) Δ pre xs Rs (onePath Rs pre es leaf)
  | [], _, pre, [], leaf, _, _, _, _, _, _, _, hl, _ => ⟨hl, trivial⟩
  | R :: Rs, Q, pre, (a, x) :: es, leaf, hQ, hr, hp, Δ, hΔ, hargs, hes, hl, hnb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ hTs)
    have hQ' : (Q ++ [R]) ++ Rs = Ts := by simp [← hQ]
    have hargs' : ArgsEq Δ Ts ((pre ++ [a]) ++ es.map (·.1)) ((pre ++ [a]) ++ es.map (·.1)) := by
      simpa using hargs
    obtain ⟨hw, hcI⟩ := onePath_spec hTs Rs (Q ++ [R]) (pre ++ [a]) es leaf hQ' hr
      (by simp [hp]) hΔ hargs' (fun p hp => hes p (.tail _ hp)) hl hnb
    have hpa : ArgsEq Δ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hargs').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have hRp := hR.Lsubst hΔ (hpa.take hp hp).2.2
    obtain ⟨hxw, hxl⟩ := hes (a, x) (.head _)
    have hkx : x.1 ≤ (onePath Rs (pre ++ [a]) es leaf).1 :=
      Nat.le_trans hxl (onePath_level Rs (pre ++ [a]) es leaf)
    refine ⟨⟨by simp, fun e he => ?_, ⟨fun e he => ?_, fun e he e' he' Θ τ hΘ W _ _ => ?_⟩,
      .refl hRp⟩, .inr ⟨_, _, _, rfl, .refl hRp, fun e he => ?_⟩⟩
    · cases List.mem_singleton.1 he; exact onePath_not_bot Rs (pre ++ [a]) es leaf hnb
    · cases List.mem_singleton.1 he; exact ⟨.refl hRp, ha, (Shape.lift_wf hkx).2 hxw, hw⟩
    · cases List.mem_singleton.1 he; cases List.mem_singleton.1 he'
      exact (hw.subst hΘ W).coherent
    · cases List.mem_singleton.1 he; exact hcI

/-- A one-path shape of the head, labelled by the arguments read at the stage and fed by their
approximants, has its leaf as an approximant of the full application. -/
theorem onePath_interp {Ts : List VExpr} (hTs : ⊢ Ts.reverse) {Γ Δ : List VExpr} (hΔ : ⊢ Δ)
    {σ ρ} (W : SubstEq Δ σ σ Γ) {f : VExpr} {g : VExpr → TShape} {leaf : TShape}
    (hl : leaf.WF Δ) (hnb : ¬ leaf.2.IsBot) :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = Ts → rest.length = Rs.length →
      pre.length = Q.length → ArgsEq Γ Ts (pre ++ rest) (pre ++ rest) →
      (∀ a ∈ rest, Interp Δ Γ a σ ρ (g a) ∧ (g a).1 ≤ leaf.1) →
      Interp Δ Γ (.appN f pre) σ ρ
        (onePath Rs (pre.map (·.subst σ)) (rest.map fun a => (a.subst σ, g a)) leaf) →
      Interp Δ Γ (.appN f (pre ++ rest)) σ ρ leaf
  | [], _, pre, rest, _, hr, _, _, _, h => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    simpa [onePath] using h
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, hall, hg, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = Ts := by simp [← hQ]
    have hall' : ArgsEq Γ Ts ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have haσ := ha.Lsubst hΔ W
    rw [subst_consList_map] at haσ
    obtain ⟨_, hAty⟩ := haσ.LisType hΔ
    have hallσ := hall'.subst hΔ W
    obtain ⟨hax, hxl⟩ := hg a (.head _)
    have hstep : Interp Δ Γ (.appN f (pre ++ [a])) σ ρ
        (onePath Rs ((pre ++ [a]).map (·.subst σ)) (rest.map fun a => (a.subst σ, g a)) leaf) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := onePath_spec hTs Rs (Q ++ [R]) ((pre ++ [a]).map (·.subst σ))
          (rest.map fun a => (a.subst σ, g a)) leaf hQ' (by simp; omega)
          (by simp [hp]) hΔ
          (by simpa [Function.comp_def] using hallσ)
          (fun p hp => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
            exact ⟨(hg b (.tail _ hb)).1.wf, (hg b (.tail _ hb)).2⟩)
          hl hnb
      have hw := hw
      have hkx : (g a).1 ≤ (onePath Rs ((pre ++ [a]).map (·.subst σ))
          (rest.map fun a => (a.subst σ, g a)) leaf).1 :=
        Nat.le_trans hxl (onePath_level ..)
      refine .app h hax ?_ (.refl hw) ?_
      · simp only [List.map_append, List.map_singleton] at hkx hw ⊢
        refine .entry _ (List.mem_singleton_self _) (.refl hAty haσ) ?_
        exact TShape.lift_le_self hΔ hkx hax.wf
      · refine .of_typed ha ?_
        rw [subst_consList_map]; exact .refl hAty
    have := onePath_interp hTs hΔ W hl hnb Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr
      (by simp [hp]) hall' (fun b hb => hg b (.tail _ hb)) hstep
    simpa using this

/-! ## Slots read in a sub-telescope -/

/-- `onePath_interp`, with each argument's input given with it. -/
theorem onePath_interp' {Ts : List VExpr} (hTs : ⊢ Ts.reverse) {Γ Δ : List VExpr} (hΔ : ⊢ Δ)
    {σ ρ} (W : SubstEq Δ σ σ Γ) {f : VExpr} {leaf : TShape}
    (hl : leaf.WF Δ) (hnb : ¬ leaf.2.IsBot) :
    ∀ (Rs Q pre : List VExpr) (es : List (VExpr × TShape)), Q ++ Rs = Ts →
      es.length = Rs.length → pre.length = Q.length →
      ArgsEq Γ Ts (pre ++ es.map (·.1)) (pre ++ es.map (·.1)) →
      (∀ p ∈ es, Interp Δ Γ p.1 σ ρ p.2 ∧ p.2.1 ≤ leaf.1) →
      Interp Δ Γ (.appN f pre) σ ρ
        (onePath Rs (pre.map (·.subst σ)) (es.map fun p => (p.1.subst σ, p.2)) leaf) →
      Interp Δ Γ (.appN f (pre ++ es.map (·.1))) σ ρ leaf
  | [], _, pre, es, _, hr, _, _, _, h => by
    obtain rfl : es = [] := List.eq_nil_of_length_eq_zero hr
    simpa [onePath] using h
  | R :: Rs, Q, pre, (a, x) :: es, hQ, hr, hp, hall, hg, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = Ts := by simp [← hQ]
    have hall' : ArgsEq Γ Ts ((pre ++ [a]) ++ es.map (·.1)) ((pre ++ [a]) ++ es.map (·.1)) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have haσ := ha.Lsubst hΔ W
    rw [subst_consList_map] at haσ
    obtain ⟨_, hAty⟩ := haσ.LisType hΔ
    have hallσ := hall'.subst hΔ W
    obtain ⟨hax, hxl⟩ := hg (a, x) (.head _)
    have hstep : Interp Δ Γ (.appN f (pre ++ [a])) σ ρ
        (onePath Rs ((pre ++ [a]).map (·.subst σ)) (es.map fun p => (p.1.subst σ, p.2)) leaf) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := onePath_spec hTs Rs (Q ++ [R]) ((pre ++ [a]).map (·.subst σ))
          (es.map fun p => (p.1.subst σ, p.2)) leaf hQ' (by simp; omega)
          (by simp [hp]) hΔ
          (by simpa [Function.comp_def] using hallσ)
          (fun p hp => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
            exact ⟨(hg b (.tail _ hb)).1.wf, (hg b (.tail _ hb)).2⟩)
          hl hnb
      have hkx : x.1 ≤ (onePath Rs ((pre ++ [a]).map (·.subst σ))
          (es.map fun p => (p.1.subst σ, p.2)) leaf).1 :=
        Nat.le_trans hxl (onePath_level ..)
      refine .app h hax ?_ (.refl hw) ?_
      · simp only [List.map_append, List.map_singleton] at hkx hw ⊢
        refine .entry _ (List.mem_singleton_self _) (.refl hAty haσ) ?_
        exact TShape.lift_le_self hΔ hkx hax.wf
      · refine .of_typed ha ?_
        rw [subst_consList_map]; exact .refl hAty
    have := onePath_interp' hTs hΔ W hl hnb Rs (Q ++ [R]) (pre ++ [a]) es hQ' hr
      (by simp [hp]) hall' (fun b hb => hg b (.tail _ hb)) hstep
    simpa using this

/-- **A slot of an admissible stage, read in a context it is lifted from.** The variable that a
lift sends the head of `A :: Ψ` to has a slot typed at an approximant of `A`, read at any stage
and valuation that agree with the lifted ones on `Ψ`. -/
theorem Adm.slot_at {Δ Γ Ψ : List VExpr} {A : VExpr} {σ ρ} {l : Lift} (hAdm : Adm Δ Γ σ ρ)
    (hΨA : ⊢ (A :: Ψ)) (WΨ : Ctx.Lift' l (A :: Ψ) Γ) {τ : Subst} {ρ' : Valuation}
    (hτ : ∀ i < Ψ.length, σ (l.liftVar (i + 1)) = τ i)
    (hρ' : ∀ i < Ψ.length, (ρ (l.liftVar (i + 1))).LE Δ (ρ' i))
    (hty : TypedAt Γ (A.lift.lift' l) .type) :
    ∃ a, Interp Δ Ψ A τ ρ' a ∧ a.HasType Δ .type ∧
      a.Slot Δ (A.subst τ) (σ (l.liftVar 0)) (ρ (l.liftVar 0)) := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hΨA' := hΨA
  obtain ⟨hΨ, u, hA⟩ := hΨA
  have hlk : Lookup Γ (l.liftVar 0) (A.lift.lift' l) := Lookup.zero.weak' WΨ
  obtain ⟨a, ha, hsl⟩ := hAdm.lookupCanon hlk
  have hAl : A :: Ψ ⊢ A.lift : .sort u := hA.weak henv
  have h1 := ha.unweak hΔ hΨA' hAl WΨ W (fun _ => rfl)
  have Wl := W.lift_l WΨ hΨA'
  rw [← Subst.tail_cons_head (σ.lift_l l)] at h1 Wl
  rw [← Valuation.tail_push_head (fun i => ρ (l.liftVar i))] at h1
  have h2 := Interp.unweak_slot hΔ hΨ (.skip .refl) hA Wl h1
  have W2 : SubstEq Δ (σ.lift_l l).tail τ Ψ := SubstEq.congr_right (σ₂ := (σ.lift_l l).tail) Wl.tail hτ
  have h3 := Interp.stage hΔ hΨ hA W2 h2
  refine ⟨a, h3.mono_val hΔ fun i _ hlk => hρ' i hlk.lt, hty.apply hAdm ha, ?_⟩
  rw [subst_lift', lift_subst] at hsl
  exact hsl.conv (.step (hA.Lsubst' hΔ W2).symm)

/-! ## Bookkeeping -/

instance : Inhabited TShape := ⟨TShape.bot⟩

theorem TShape.follow_length : ∀ {m : TShape} {path : List Nat} {out : List (Entry TShape)},
    m.follow path = some out → out.length = path.length
  | _, [], _, h => by cases h; rfl
  | m, i :: is, out, h => by
    simp only [TShape.follow] at h
    split at h
    · cases h
    · obtain ⟨out', h', rfl⟩ := Option.map_eq_some_iff.1 h
      simp [TShape.follow_length h']

/-- Finitely many choices, made constructively. -/
theorem finite_choice {α : Type} [Inhabited α] {P : Nat → α → Prop} :
    ∀ N, (∀ r < N, ∃ a, P r a) → ∃ D : Nat → α, ∀ r < N, P r (D r)
  | 0, _ => ⟨fun _ => default, fun _ h => nomatch h⟩
  | N + 1, h => by
    obtain ⟨D, hD⟩ := finite_choice N fun r hr => h r (by omega)
    obtain ⟨a, ha⟩ := h N (by omega)
    refine ⟨fun r => if r = N then a else D r, fun r hr => ?_⟩
    by_cases e : r = N
    · subst e; simpa using ha
    · simpa [e] using hD r (by omega)

theorem LiftOf.le {Δ : List VExpr} (hΔ : ⊢ Δ) {lv : Nat} {y x : TShape} (h : LiftOf lv y x)
    (hx : x.WF Δ) (hl : x.1 ≤ lv) : x.LE Δ y := by
  obtain ⟨k, hk, rfl⟩ := h
  exact TShape.LE.le_lift hΔ (Nat.le_trans hl hk) hx

theorem LiftOf.ge {Δ : List VExpr} (hΔ : ⊢ Δ) {lv : Nat} {y x : TShape} (h : LiftOf lv y x)
    (hx : x.WF Δ) (hl : x.1 ≤ lv) : y.LE Δ x := by
  obtain ⟨k, hk, rfl⟩ := h
  exact TShape.LE.lift_le hΔ (Nat.le_trans hl hk) hx

/-- A path through a one-path shape no longer than its entries is a prefix of them. -/
theorem onePath_follow_prefix {Rs pre : List VExpr} {es : List (VExpr × TShape)} {leaf : TShape}
    {path : List Nat} {out : List (Entry TShape)}
    (h : (onePath Rs pre es leaf).follow path = some out)
    (hl : out.length ≤ (onePathEnts Rs pre es leaf).length) :
    out = (onePathEnts Rs pre es leaf).take out.length := by
  have := onePath_follow Rs pre es leaf path out h
  rw [List.take_of_length_le hl] at this
  exact (List.prefix_iff_eq_take.1 this)

/-- When the leaf has no entries, every path is a prefix of the entries. -/
theorem onePath_follow_len : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    leaf.entries = [] → ∀ (path : List Nat) (out : List (Entry TShape)),
    (onePath Rs pre es leaf).follow path = some out →
      out.length ≤ (onePathEnts Rs pre es leaf).length
  | [], _, _, _, hle, [], out, h => by cases h; simp
  | [], _, _, leaf, hle, i :: is, out, h => by simp [onePath, TShape.follow, hle] at h
  | _ :: _, _, [], _, hle, [], out, h => by cases h; simp
  | _ :: _, _, [], leaf, hle, i :: is, out, h => by simp [onePath, TShape.follow, hle] at h
  | _ :: _, _, _ :: _, _, _, [], out, h => by cases h; simp
  | R :: Rs, pre, (a, x) :: es, leaf, hle, i :: is, out, h => by
    cases i with
    | succ i => simp [onePath, TShape.follow, TShape.entries, Shape.graph] at h
    | zero =>
      simp only [onePath, TShape.follow, TShape.entries, Shape.graph, List.map_cons,
        List.map_nil, List.getElem?_cons_zero] at h
      obtain ⟨out', h', rfl⟩ := Option.map_eq_some_iff.1 h
      have := onePath_follow_len Rs (pre ++ [a]) es leaf hle is out' h'
      simp only [onePathEnts, List.length_cons]; omega

theorem zip_map_map {α β γ : Type _} (f : α → β) (g : α → γ) :
    ∀ L : List α, (L.map f).zip (L.map g) = L.map fun a => (f a, g a)
  | [] => rfl
  | _ :: L => by simp [zip_map_map f g L]

theorem forall₂_map_right {α β γ : Type _} {R : α → γ → Prop} {h : β → γ} :
    ∀ {l : List α} {L : List β}, List.Forall₂ R l (L.map h) ↔ List.Forall₂ (fun a b => R a (h b)) l L
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | _ :: _, _ :: _ => ⟨fun | .cons h t => .cons h (forall₂_map_right.1 t),
      fun | .cons h t => .cons h (forall₂_map_right.2 t)⟩

theorem forall₂_map_inp {α : Type} {Δ : List VExpr} (hΔ : ⊢ Δ) {lv : Nat} {g : α → TShape} :
    ∀ {ents : List (Entry TShape)} {L : List α},
      List.Forall₂ (fun e a => LiftOf lv e.inp (g a)) ents L →
      (∀ a ∈ L, (g a).WF Δ ∧ (g a).1 ≤ lv) →
      List.Forall₂ (TShape.LE Δ) (L.map g) (ents.map (·.inp))
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hg =>
    .cons (h.le hΔ (hg _ (.head _)).1 (hg _ (.head _)).2)
      (forall₂_map_inp hΔ t fun a ha => hg a (.tail _ ha))

/-- The entries of a one-path shape fed by a list through two readings. -/
theorem onePathEnts_map {α : Type} {Δ : List VExpr} (hΔ : ⊢ Δ) {Rs pre : List VExpr} {L : List α}
    {f : α → VExpr} {g : α → TShape} {leaf : TShape} (hL : L.length = Rs.length)
    (hg : ∀ a ∈ L, (g a).WF Δ ∧ (g a).1 ≤ leaf.1) :
    (onePathEnts Rs pre (L.map fun a => (f a, g a)) leaf).length = L.length ∧
      (onePathEnts Rs pre (L.map fun a => (f a, g a)) leaf).map (·.tm) = L.map f ∧
      List.Forall₂ (TShape.LE Δ) (L.map g)
        ((onePathEnts Rs pre (L.map fun a => (f a, g a)) leaf).map (·.inp)) ∧
      ∀ r (hr : r < (onePathEnts Rs pre (L.map fun a => (f a, g a)) leaf).length)
        (hr' : r < L.length),
        (onePathEnts Rs pre (L.map fun a => (f a, g a)) leaf)[r].tm = f L[r] ∧
        LiftOf leaf.1 (onePathEnts Rs pre (L.map fun a => (f a, g a)) leaf)[r].inp (g L[r]) := by
  have hz : (L.map fun a => (f a, g a)).length = Rs.length := by simp [hL]
  have hlen := (onePathEnts_length _ pre _ leaf hz).trans hL.symm
  have htm := onePathEnts_tm _ pre _ leaf hz
  rw [List.map_map] at htm
  have hinp' := forall₂_map_right.1 (onePathEnts_inp _ pre _ leaf hz)
  refine ⟨hlen, htm, forall₂_map_inp hΔ hinp' hg, fun r hr hr' => ⟨?_, ?_⟩⟩
  · have := congrArg (·[r]?) htm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr',
      Option.map_some, Option.some.injEq] at this
    exact this
  · exact Forall₂.getElem' hinp' r hr hr'

theorem onePath_leafOf : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    es.length = Rs.length → (onePath Rs pre es leaf).leafOf (onePathEnts Rs pre es leaf) = leaf
  | [], _, [], _, _ => rfl
  | R :: Rs, pre, p :: es, leaf, h => by
    rw [TShape.leafOf_ne_nil _ (by obtain ⟨a, x⟩ := p; simp [onePathEnts])]
    exact onePathEnts_last _ _ _ _ h (by simp)

theorem le_foldr_max {α : Type _} (f : α → Nat) : ∀ {L : List α} {a : α}, a ∈ L →
    f a ≤ (L.map f).foldr max 0
  | _ :: _, _, .head _ => Nat.le_max_left ..
  | _ :: _, _, .tail _ h => Nat.le_trans (le_foldr_max f h) (Nat.le_max_right ..)

/-- Splitting a path through a one-path shape, no longer than its entries. -/
theorem onePath_follow_snoc' {Rs pre : List VExpr} {es : List (VExpr × TShape)} {leaf : TShape}
    {path : List Nat} {pre' : List (Entry TShape)} {e : Entry TShape}
    (h : (onePath Rs pre es leaf).follow path = some (pre' ++ [e]))
    (hl : pre'.length < (onePathEnts Rs pre es leaf).length) :
    pre' = (onePathEnts Rs pre es leaf).take pre'.length ∧
      e = (onePathEnts Rs pre es leaf)[pre'.length] ∧ path.length = pre'.length + 1 := by
  have hp := onePath_follow_prefix h (by simp; omega)
  simp only [List.length_append, List.length_singleton] at hp
  rw [List.take_add_one, List.getElem?_eq_getElem hl] at hp
  simp only [Option.toList_some] at hp
  obtain ⟨h1, h2⟩ := List.append_inj hp (by simp; omega)
  refine ⟨h1, by simpa using h2, ?_⟩
  have := TShape.follow_length h; simp at this; omega

/-- Splitting a path through a one-path shape whose leaf has no entries. -/
theorem onePath_follow_snoc {Rs pre : List VExpr} {es : List (VExpr × TShape)} {leaf : TShape}
    (hle : leaf.entries = []) {path : List Nat} {pre' : List (Entry TShape)} {e : Entry TShape}
    (h : (onePath Rs pre es leaf).follow path = some (pre' ++ [e])) :
    ∃ hr : pre'.length < (onePathEnts Rs pre es leaf).length,
      pre' = (onePathEnts Rs pre es leaf).take pre'.length ∧
      e = (onePathEnts Rs pre es leaf)[pre'.length] ∧ path.length = pre'.length + 1 := by
  have hl := onePath_follow_len Rs pre es leaf hle path _ h
  simp only [List.length_append, List.length_singleton] at hl
  have hr : pre'.length < (onePathEnts Rs pre es leaf).length := by omega
  exact ⟨hr, onePath_follow_snoc' h hr⟩

/-- The one path, followed to its end. -/
theorem onePath_follow_full : ∀ (Rs pre : List VExpr) (es : List (VExpr × TShape)) (leaf : TShape),
    es.length = Rs.length →
      (onePath Rs pre es leaf).follow (List.replicate es.length 0) =
        some (onePathEnts Rs pre es leaf)
  | [], _, [], _, _ => rfl
  | _ :: Rs, pre, (a, x) :: es, leaf, h => by
    have := onePath_follow_full Rs (pre ++ [a]) es leaf (by simpa using h)
    simp only [List.length_cons, List.replicate_succ, onePath, onePathEnts, TShape.follow,
      TShape.entries, Shape.graph, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.map_eq_some_iff]
    exact ⟨_, this, rfl⟩

/-- A variable's slot; anything else gets `⊥`. -/
def vslot (ρ : Valuation) : VExpr → TShape
  | .bvar i => ρ i
  | _ => TShape.bot

theorem vslot_ofList_bvars (I : List TShape) {n k : Nat} (h : I.length = n + k) :
    (VExpr.bvars n k).map (vslot (Valuation.ofList I)) = I.take n := by
  apply List.ext_getElem (by simp [VExpr.bvars, h])
  intro i h1 h2
  simp only [List.length_map, VExpr.bvars, List.length_reverse, List.length_range] at h1
  simp only [VExpr.bvars, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range, List.getElem_take, vslot, Valuation.ofList]
  rw [List.getElem?_reverse (by omega)]
  have e : I.length - 1 - (n - 1 - i + k) = i := by omega
  rw [e, List.getElem?_eq_getElem (by omega)]
  rfl

theorem map_pair_eq {α α' β γ : Type _} {f : α → β} {f' : α' → β} {h : α → γ} {h' : α' → γ} :
    ∀ {L : List α} {L' : List α'}, L.map f = L'.map f' → L.map h = L'.map h' →
      L.map (fun a => (f a, h a)) = L'.map (fun a => (f' a, h' a))
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by simp at h1
  | _ :: _, [], h1, _ => by simp at h1
  | _ :: L, _ :: L', h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2 ⊢
    exact ⟨Prod.ext h1.1 h2.1, map_pair_eq h1.2 h2.2⟩

theorem liftOf_inputs {K : Nat} {σ : Subst} {g : VExpr → TShape} :
    ∀ {L : List VExpr} {E : List (Entry TShape)},
      List.Forall₂ (fun e p => LiftOf K e.inp p.2) E (L.map fun a => (a.subst σ, g a)) →
      (∀ a ∈ L, (g a).1 ≤ K) →
      List.Forall₂ (fun a y => ∃ k, (g a).1 ≤ k ∧ y = ((g a).2.lift k).T) L (E.map (·.inp))
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons ⟨k, hk', he⟩ hs, hk =>
    .cons ⟨k, Nat.le_trans (hk _ (.head _)) hk', he⟩ (liftOf_inputs hs fun b hb => hk b (.tail _ hb))

theorem liftOf_inputsE {K : Nat} {σ : Subst} :
    ∀ {L : List (VExpr × TShape)} {E : List (Entry TShape)},
      List.Forall₂ (fun e p => LiftOf K e.inp p.2) E (L.map fun a => (a.1.subst σ, a.2)) →
      (∀ a ∈ L, a.2.1 ≤ K) →
      List.Forall₂ (fun a y => ∃ k, a.2.1 ≤ k ∧ y = (a.2.2.lift k).T) L (E.map (·.inp))
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons ⟨k, hk', he⟩ hs, hk =>
    .cons ⟨k, Nat.le_trans (hk _ (.head _)) hk', he⟩ (liftOf_inputsE hs fun b hb => hk b (.tail _ hb))

theorem TShape.Reach.dt_congr {Δ : List VExpr} {dt dt' : List VExpr → VExpr} {pre p ls vs r}
    (h : TShape.Reach Δ dt pre p ls vs r)
    (he : ∀ j < ls.length, dt (pre ++ ls.take j) = dt' (pre ++ ls.take j)) :
    TShape.Reach Δ dt' pre p ls vs r := by
  induction h with
  | nil => exact .nil
  | @cons pre n A B d g l v q ls vs r hA hev _ ih =>
    have h0 := he 0 (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    refine .cons (h0 ▸ hA) hev (ih fun j hj => ?_)
    have := he (j+1) (by simp; omega)
    simpa [List.take_succ_cons] using this
  | skip _ ih =>
    refine .skip (ih fun j hj => ?_)
    have := he (j+1) (by simp; omega)
    simpa [List.take_succ_cons] using this
  | join _ _ hc ih₁ ih₂ => exact .join (ih₁ he) (ih₂ he) hc

section
variable {cn : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {c : VConstructor}
  {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
  (hlen : ls.length = d.uvars) (h1 : T.ctors = [c])

theorem teleEntry_field {pre : List VExpr} (hp : pre.length < c.fields.length) :
    teleEntry (ctorArgTys d c ls) (d.params.length + pre.length) =
      ((c.fields[pre.length]?.map VField.type).getD default).instL ls := by
  simp [teleEntry, ctorArgTys, List.getElem?_append_right, List.getElem?_map,
    List.getElem?_eq_getElem hp]

include hc hls hlen in
/-- **The field telescope's code at a constructor application**: a code of the field telescope at
the parameters' labels and approximants, along which each field's approximant is hereditarily
typed and named at the domain of the code reached through the fields before it. -/
theorem fieldCodeE {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ) {es : List (VExpr × TShape)}
    (hargs : ArgsEq Γ (ctorArgTys d c ls) (es.map (·.1)) (es.map (·.1)))
    (hg : ∀ a ∈ es, Interp Δ Γ a.1 σ ρ a.2)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2) :
    ∃ fc : TShape, ∃ inps : List TShape,
      Interp Δ (d.params.map (·.instL ls)).reverse
        (.foralls (c.fields.map (·.type.instL ls)) (.sort (.succ .zero)))
        (Subst.dflt.consList ((es.take d.params.length).map (·.1.subst σ)))
        (Valuation.ofList ((es.take d.params.length).map (·.2))) fc ∧
      fc.HasType Δ .type ∧
      List.Forall₂ (fun a y => ∃ k, a.2.1 ≤ k ∧ y = (a.2.2.lift k).T)
        (es.drop d.params.length) inps ∧
      ∀ (i : Nat) (y : TShape) (l : VExpr), inps[i]? = some y →
        ((es.drop d.params.length).map (·.1.subst σ))[i]? = some l → ∃ q,
        TShape.Reach Δ (c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ))) [] fc
          (((es.drop d.params.length).map (·.1.subst σ)).take i) (inps.take i) q ∧
        TShape.Named Δ q.dom y l ∧
        (y.2 ≠ .bot → q.DomAt Δ (c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ))
          (((es.drop d.params.length).map (·.1.subst σ)).take i))) := by
  have hTs : ⊢ (ctorArgTys d c ls).reverse := hc.tele' hls
  have hal : es.length = d.params.length + c.fields.length := by simpa using hargs.1
  have hgw : ∀ a ∈ es, a.2.WF Δ := fun a ha => (hg a ha).wf
  obtain ⟨K, hK⟩ : ∃ K, ∀ a ∈ es, a.2.1 ≤ K :=
    ⟨_, fun a ha => le_foldr_max (fun a => a.2.1) ha⟩
  -- the one path through the fields, ending in a sort shape above the inputs
  generalize hleaf : (Shape.T (n := K) (.sort (Univ.mk .zero)) : TShape) = leaf₀
  have hl0 : leaf₀.1 = K := by rw [← hleaf]
  have hl0w : leaf₀.WF Δ := by rw [← hleaf]; cases K <;> trivial
  have hl0nb : ¬ leaf₀.2.IsBot := by rw [← hleaf]; cases K <;> exact id
  have hl0e : leaf₀.entries = [] := by rw [← hleaf]; cases K <;> rfl
  have hQ : (ctorArgTys d c ls).take d.params.length ++ (ctorArgTys d c ls).drop d.params.length =
      ctorArgTys d c ls := List.take_append_drop _ _
  have hQl : ((ctorArgTys d c ls).take d.params.length).length = d.params.length := by simp
  have hRl : ((ctorArgTys d c ls).drop d.params.length).length = c.fields.length := by simp
  have hLσ : ArgsEq Δ (ctorArgTys d c ls) (es.map (·.1.subst σ)) (es.map (·.1.subst σ)) := by
    simpa [List.map_map, Function.comp_def] using hargs.subst hΔ W
  have hargsS : ArgsEq Δ (ctorArgTys d c ls) ((es.take d.params.length).map (·.1.subst σ) ++
      ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)).map (·.1))
      ((es.take d.params.length).map (·.1.subst σ) ++
      ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)).map (·.1)) := by
    simp only [List.map_map, Function.comp_def]
    rw [← List.map_append, List.take_append_drop]; exact hLσ
  have hgl : ∀ a ∈ es.drop d.params.length, a.2.WF Δ ∧ a.2.1 ≤ leaf₀.1 :=
    fun a ha => ⟨hgw a (List.mem_of_mem_drop ha), hl0 ▸ hK a (List.mem_of_mem_drop ha)⟩
  obtain ⟨hmw, hmC⟩ := onePath_spec hTs _ _ _ ((es.drop d.params.length).map fun a =>
      (a.1.subst σ, a.2)) leaf₀ hQ (by simp [hal]) (by simp; omega) hΔ hargsS
    (fun p hp => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact hgl a ha) hl0w hl0nb
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ
    (Rs := (ctorArgTys d c ls).drop d.params.length) (pre := (es.take d.params.length).map
      (·.1.subst σ)) (f := (·.1.subst σ)) (g := Prod.snd) (leaf := leaf₀) (by simp [hal]) hgl
  -- the nodes' domain codes
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r a => ∀ hr : r < es.length,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    es.length fun r hr => by
      obtain ⟨a, ha⟩ := hdom r hr; exact ⟨a, fun _ => ha⟩
  have hpre {path pre e} (hf : (onePath ((ctorArgTys d c ls).drop d.params.length)
      ((es.take d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)) leaf₀).follow path =
        some (pre ++ [e])) :
      ∃ hr : d.params.length + pre.length < es.length,
        d.params.length + path.length - 1 = d.params.length + pre.length ∧
        (es.take d.params.length).map (·.1.subst σ) ++ pre.map (·.tm) =
          (es.take (d.params.length + pre.length)).map (·.1.subst σ) ∧
        List.Forall₂ (TShape.LE Δ) ((es.take (d.params.length + pre.length)).map (·.2))
          ((es.take d.params.length).map (·.2) ++ pre.map (·.inp)) ∧
        e.tm = es[d.params.length + pre.length].1.subst σ ∧
        LiftOf leaf₀.1 e.inp (es[d.params.length + pre.length].2) := by
    obtain ⟨hr, h1', h2', hpl⟩ := onePath_follow_snoc hl0e hf
    have hEl' := hEl
    simp only [List.length_drop] at hEl'
    have hr' : d.params.length + pre.length < es.length := by omega
    have hpt : pre.map (·.tm) = ((es.drop d.params.length).map (·.1.subst σ)).take pre.length := by
      rw [congrArg (List.map (·.tm)) h1', List.map_take, hEtm]
    have hpi : pre.map (·.inp) = (List.map (·.inp) (onePathEnts
        ((ctorArgTys d c ls).drop d.params.length) ((es.take d.params.length).map (·.1.subst σ))
        ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)) leaf₀)).take pre.length := by
      rw [congrArg (List.map (·.inp)) h1', List.map_take]
    refine ⟨hr', by omega, ?_, ?_, ?_, ?_⟩
    · rw [hpt, take_add', List.map_append, ← List.map_take]
    · rw [take_add', List.map_append, hpi]
      refine Forall₂.append' (Forall₂.of_refl fun x hx => .refl ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact hgw a (List.mem_of_mem_take ha)
      · have := Forall₂.take' pre.length hEinp
        simpa [List.map_take, List.map_drop] using this
    · obtain ⟨htm, hinp⟩ := hEr pre.length hr (by simp; omega)
      rw [h2', htm, List.getElem_drop]
    · obtain ⟨htm, hinp⟩ := hEr pre.length hr (by simp; omega)
      rw [h2']; rw [List.getElem_drop] at hinp; exact hinp
  have hB : (ctorArgTys d c ls).reverse ⊢ VExpr.sort (.succ .zero) : .sort (.succ (.succ .zero)) :=
    VEnv.HasType.sort trivial
  have hp : ArgsEq Δ ((ctorArgTys d c ls).take d.params.length)
      ((es.take d.params.length).map (·.1.subst σ)) ((es.take d.params.length).map (·.1.subst σ)) :=
    (hQ ▸ hargsS).take (by simp; omega) (by simp; omega)
  obtain ⟨fc, hfcI, hfcT, -, -, hfcC⟩ := curriedCode (Ts := ctorArgTys d c ls) (hed := none) hTs hB hΔ
    _ _ hQ (p := (es.take d.params.length).map (·.1.subst σ))
    (xs := (es.take d.params.length).map (·.2))
    (dom := fun path => D (d.params.length + path.length - 1)) hp
    (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hgw a (List.mem_of_mem_take ha))
    hmw hmC
    (fun path pre e hf _ => by
      obtain ⟨hr, hpl, hst, hval, -, -⟩ := hpre hf
      have := ((hD _ hr) hr).1
      rw [hpl, hQl, hst]
      exact this.mono_val hΔ fun {i _} _ => Valuation.ofList_le hval i)
    (fun path pre e hf _ => by
      obtain ⟨hr, hpl, hst, -, htm, hinp⟩ := hpre hf
      obtain ⟨-, hty, hsl⟩ := (hD _ hr) hr
      rw [hpl, hQl, hst, htm]
      obtain ⟨k, hk, he⟩ := hinp
      rw [he]
      exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans (hK _ (List.getElem_mem _)) (hl0 ▸ hk)),
        hsl.2⟩)
    (fun path es hf hl => by
      have hl' := onePath_follow_len _ _ _ _ hl0e path es hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by rw [hEl]; simp [hal] at hl ⊢; omega)] at hout
      subst hout
      rw [onePath_leafOf _ _ _ _ (by simp [hal])]
      refine ⟨TShape.sort (Univ.mk (.succ .zero)), .sort (.refl trivial), .sort rfl,
        ⟨_, rfl, TyEq.refl (VEnv.HasType.sort trivial)⟩, ?_⟩
      rw [← hleaf]
      exact .base (fun h => h) (.sort rfl) (by cases K <;> trivial))
  have hdt (pre : List VExpr) (hp : pre.length < c.fields.length) :
      (teleEntry (ctorArgTys d c ls) (((ctorArgTys d c ls).take d.params.length).length +
        pre.length)).subst (Subst.dflt.consList ((es.take d.params.length).map (·.1.subst σ) ++ pre)) =
      c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ)) pre := by
    rw [hQl, teleEntry_field hp]; rfl
  have hzl : ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)).length =
      ((ctorArgTys d c ls).drop d.params.length).length := by simp [hal]
  refine ⟨fc, (onePathEnts ((ctorArgTys d c ls).drop d.params.length)
    ((es.take d.params.length).map (·.1.subst σ))
    ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)) leaf₀).map (·.inp), ?_, hfcT,
    ?_, ?_⟩
  · have e1 : (ctorArgTys d c ls).take d.params.length = d.params.map (·.instL ls) := by
      simp [ctorArgTys, List.map_append]
    have e2 : (ctorArgTys d c ls).drop d.params.length = c.fields.map (·.type.instL ls) := by
      simp [ctorArgTys, List.map_append, List.map_map, Function.comp_def]
    rw [e1, e2] at hfcI; exact hfcI
  · refine liftOf_inputsE (hl0 ▸ onePathEnts_inp _ _ _ leaf₀ hzl) fun a ha =>
      hK a (List.mem_of_mem_drop ha)
  · intro i y l hy hl
    have hfull := onePath_follow_full _ ((es.take d.params.length).map (·.1.subst σ)) _ leaf₀ hzl
    have hi : i < (onePathEnts ((ctorArgTys d c ls).drop d.params.length)
        ((es.take d.params.length).map (·.1.subst σ))
        ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)) leaf₀).length := by
      have := (List.getElem?_eq_some_iff.1 hy).1; simpa using this
    obtain ⟨q, hR, hN, hDm⟩ := hfcC _ _ hfull (by rw [hEl]; simp [hal]) i hi
    have hye : (onePathEnts ((ctorArgTys d c ls).drop d.params.length)
        ((es.take d.params.length).map (·.1.subst σ))
        ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)) leaf₀)[i].inp = y := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hy
      exact Option.some.inj hy
    have hle : (onePathEnts ((ctorArgTys d c ls).drop d.params.length)
        ((es.take d.params.length).map (·.1.subst σ))
        ((es.drop d.params.length).map fun a => (a.1.subst σ, a.2)) leaf₀)[i].tm = l := by
      have := congrArg (·[i]?) hEtm
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hl] at this
      exact Option.some.inj this
    rw [hEtm] at hR hDm
    simp only [List.nil_append] at hDm
    rw [hye, hle] at hN
    rw [hye] at hDm
    have hil : i ≤ c.fields.length := by
      have := (List.getElem?_eq_some_iff.1 hl).1; simp [hal] at this; omega
    refine ⟨q, hR.dt_congr fun j hj => ?_, hN, fun hb => ?_⟩
    · simp only [List.nil_append]
      exact hdt _ (by simp at hj ⊢; omega)
    · have := hDm hb
      rwa [hdt _ (by have := (List.getElem?_eq_some_iff.1 hl).1; simp [hal] at this ⊢; omega)]
        at this

include hc hls hlen h1 in
/-- **A type former with one constructor applied to arguments**, given approximants of the
parameters with codes of their types and a code of the fields' telescope at them, has its atom at
the arguments' labels and that field code, weakened past the indices, among its approximants. -/
theorem indApp_interpX {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {args : List VExpr} (hargs : ArgsEq Γ (indArgTys d T ls) args args)
    {ins : List TShape} (hinl : ins.length = d.params.length)
    (hin : ∀ r (hr : r < d.params.length), Interp Δ Γ (args[r]'(by have := hargs.1; simp at this; omega)) σ ρ (ins[r]'(by omega)))
    (hdom : ∀ r (hr : r < d.params.length), ∃ a,
      Interp Δ (teleCtx (indArgTys d T ls) r) (teleEntry (indArgTys d T ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ))) (Valuation.ofList (ins.take r)) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (indArgTys d T ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ))))
        ((args[r]'(by have := hargs.1; simp at this; omega)).subst σ) (ins[r]'(by omega)))
    {fc : TShape}
    (hfcI : Interp Δ (d.params.map (·.instL ls)).reverse
      (.foralls (c.fields.map (·.type.instL ls)) (.sort (.succ .zero)))
      (Subst.dflt.consList ((args.take d.params.length).map (·.subst σ)))
      (Valuation.ofList ins) fc)
    (hfcT : fc.HasType Δ .type) {M : Nat} (hM : fc.1 ≤ M) (hgM : ∀ x ∈ ins, x.1 ≤ M) :
    Interp Δ Γ (.appN (.const T.name ls) args) σ ρ
      (TShape.indAtomF T.name ls (args.map (·.subst σ)) (fc.lift M)) := by
  have hT := hc.1.ind
  have hTs' : ⊢ (indArgTys d T ls).reverse := hT.argTele hls
  have hal : args.length = d.params.length + T.indices.length := by simpa using hargs.1
  have hinw : ∀ x ∈ ins, x.WF Δ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    exact (hin r (by omega)).wf
  generalize hps : (args.take d.params.length).map (·.subst σ) = ps
  generalize his : (args.drop d.params.length).map (·.subst σ) = is
  have hpsl : ps.length = d.params.length := by rw [← hps]; simp; omega
  have hisl : is.length = T.indices.length := by rw [← his]; simp; omega
  have hres : args.map (·.subst σ) = ps ++ is := by
    rw [← hps, ← his, ← List.map_append, List.take_append_drop]
  rw [hres]
  -- the entries of the path through the type former's telescope
  generalize hL : ps.zip ins ++ is.map (fun x => (x, TShape.bot)) = L
  have hz1 : (ps.zip ins).map (·.1) = ps := List.map_fst_zip (by omega)
  have hz2 : (ps.zip ins).map (·.2) = ins := List.map_snd_zip (by omega)
  have hzl : (ps.zip ins).length = d.params.length := by simp [hpsl, hinl]
  have hL1 : L.map (·.1) = ps ++ is := by
    rw [← hL, List.map_append, hz1, List.map_map]; simp [Function.comp_def]
  have hLl : L.length = (indArgTys d T ls).length := by
    rw [← hL]; simp [hisl, hzl]
  have hLtake : ∀ r ≤ d.params.length, (L.take r).map (·.1) = (args.take r).map (·.subst σ) ∧
      (L.take r).map (·.2) = ins.take r := by
    intro r hr
    rw [← hL, List.take_append_of_le_length (by omega)]
    refine ⟨?_, ?_⟩
    · rw [List.map_take, hz1, ← hps, ← List.map_take, List.take_take, Nat.min_eq_left hr]
    · rw [List.map_take, hz2]
  have hLget : ∀ r (hr : r < d.params.length) (h' : r < L.length),
      L[r] = ((args[r]'(by omega)).subst σ, ins[r]'(by omega)) := by
    intro r hr h'
    subst hL
    rw [List.getElem_append_left (by omega)]
    simp only [List.getElem_zip]
    congr 1
    simp only [← hps, List.getElem_map, List.getElem_take]
  have hLbot : ∀ r (hr : d.params.length ≤ r) (h' : r < L.length), L[r].2 = TShape.bot := by
    intro r hr h'
    subst hL
    rw [List.getElem_append_right (by omega)]
    simp
  have hLw : ∀ a ∈ L, a.2.WF Δ := by
    intro a ha
    rw [← hL] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hinw _ (List.of_mem_zip ha).2
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact TShape.WF.bot (n := 0)
  have hLM : ∀ a ∈ L, a.2.1 ≤ M := by
    intro a ha
    rw [← hL] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hgM _ (List.of_mem_zip ha).2
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact Nat.zero_le _
  have hp' : ArgsEq Δ (indArgTys d T ls) (ps ++ is) (ps ++ is) := by
    rw [← hres]; simpa [List.map_map, Function.comp_def] using hargs.subst hΔ W
  -- the field code at the whole telescope
  have hPs : ⊢ (d.params.map (·.instL ls)).reverse := by
    have := hT.params_tele.instL hls
    simpa [List.map_reverse] using this
  have hfcI' : Interp Δ (indArgTys d T ls).reverse (indFields T ls) (Subst.dflt.consList (ps ++ is))
      (Valuation.ofList (L.map (·.2))) fc := by
    have e2 : L.map (·.2) = ins ++ is.map (fun _ => TShape.bot) := by
      rw [← hL, List.map_append, hz2]; simp [Function.comp_def]
    rw [hps] at hfcI
    have := hfcI.liftN_base (Is := T.indices.map (·.instL ls)) (is := is) (ys :=
      is.map (fun _ => TShape.bot)) hPs (by simp [hisl]) (by simp [hisl])
    rw [indFields_eq_liftN h1, e2]
    simpa [indArgTys, List.map_append, List.reverse_append] using this
  -- the one path, ending in the atom at the field code
  have hfcw : (fc.lift M).WF Δ := (Shape.lift_wf (s := fc.2) hM).2 (TShape.HasType.wf hfcT).1
  generalize hLT : TShape.indAtomF T.name ls (ps ++ is) (fc.lift M) = leafT
  have hl0 : leafT.1 = M + 1 := by rw [← hLT]; rfl
  have hlTw : leafT.WF Δ := by rw [← hLT]; exact TShape.indAtomF_wf (hT.argsEq hls hlen hp') hfcw
  have hlTnb : ¬ leafT.2.IsBot := by rw [← hLT]; exact id
  have hlTe : leafT.entries = [] := by rw [← hLT]; rfl
  have hgl : ∀ a ∈ L, a.2.WF Δ ∧ a.2.1 ≤ leafT.1 :=
    fun a ha => ⟨hLw a ha, hl0 ▸ Nat.le_succ_of_le (hLM a ha)⟩
  obtain ⟨hcsw, hcsC⟩ := onePath_spec hTs' (indArgTys d T ls) [] [] L leafT rfl hLl rfl hΔ
    (by simpa [hL1] using hp') (fun p hp => hgl p hp) hlTw hlTnb
  have hLid : L.map (fun a => (a.1, a.2)) = L := by simp
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ (Rs := indArgTys d T ls) (pre := [])
    (L := L) (f := (·.1)) (g := (·.2)) (leaf := leafT) hLl hgl
  rw [hLid] at hEl hEtm hEinp hEr
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r a => ∀ hr : r < d.params.length,
      Interp Δ (teleCtx (indArgTys d T ls) r) (teleEntry (indArgTys d T ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ))) (Valuation.ofList (ins.take r)) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (indArgTys d T ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ))))
        ((args[r]'(by have := hargs.1; simp at this; omega)).subst σ) (ins[r]'(by omega)))
    d.params.length fun r hr => by
      obtain ⟨a, ha⟩ := hdom r hr; exact ⟨a, fun _ => ha⟩
  have hpre {path pre e} (hf : (onePath (indArgTys d T ls) [] L leafT).follow path =
        some (pre ++ [e])) :
      ∃ hr : pre.length < L.length, path.length - 1 = pre.length ∧
        pathStage pre = Subst.dflt.consList ((L.take pre.length).map (·.1)) ∧
        List.Forall₂ (TShape.LE Δ) ((L.take pre.length).map (·.2)) (pre.map (·.inp)) ∧
        e.tm = L[pre.length].1 ∧ LiftOf leafT.1 e.inp L[pre.length].2 := by
    obtain ⟨hr, h1', h2', hpl⟩ := onePath_follow_snoc hlTe hf
    have hr' : pre.length < L.length := by omega
    have hpt : pre.map (·.tm) = (L.map (·.1)).take pre.length := by
      rw [congrArg (List.map (·.tm)) h1', List.map_take, hEtm]
    have hpi : pre.map (·.inp) = (List.map (·.inp) (onePathEnts (indArgTys d T ls) [] L leafT)).take
        pre.length := by
      rw [congrArg (List.map (·.inp)) h1', List.map_take]
    refine ⟨hr', by omega, ?_, ?_, ?_, ?_⟩
    · rw [pathStage, hpt, List.map_take]
    · rw [hpi]
      have := Forall₂.take' pre.length hEinp
      rwa [← List.map_take] at this
    · obtain ⟨htm, -⟩ := hEr pre.length hr hr'
      rw [h2', htm]
    · obtain ⟨-, hi⟩ := hEr pre.length hr hr'
      rw [h2']; exact hi
  have DT : IndData Δ T.name d T ls (onePath (indArgTys d T ls) [] L leafT)
      (fun path => if path.length - 1 < d.params.length then D (path.length - 1) else TShape.bot)
      (fun _ => fc.lift M) := by
    refine ⟨hcsC, hcsw, fun path pre e hf _ => ?_, fun path pre e hf _ => ?_,
      fun path es' hf hl => ?_, fun path es' hf hl => ?_⟩
    · obtain ⟨hr, hpl, hst, hval, -, -⟩ := hpre hf
      by_cases hn : pre.length < d.params.length
      · obtain ⟨e1, e2⟩ := hLtake _ (Nat.le_of_lt hn)
        rw [hpl, ite_eq_left hn, hst, e1]
        rw [e2] at hval
        exact ((hD pre.length hn) hn).1.mono_val hΔ fun {i _} _ => Valuation.ofList_le hval i
      · rw [hpl, ite_eq_right hn]; exact .bot
    · obtain ⟨hr, hpl, hst, -, htm, hi⟩ := hpre hf
      obtain ⟨k, hk, he⟩ := hi
      by_cases hn : pre.length < d.params.length
      · obtain ⟨-, hty, hsl⟩ := (hD pre.length hn) hn
        obtain ⟨e1, -⟩ := hLtake _ (Nat.le_of_lt hn)
        rw [hpl, ite_eq_left hn, hst, e1, htm, hLget _ hn hr]
        rw [hLget _ hn hr] at he
        rw [he]
        exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans
          (Nat.le_trans (hgM _ (List.getElem_mem _)) (Nat.le_succ M)) (by omega)), hsl.2⟩
      · rw [hpl, ite_eq_right hn]
        rw [hLbot _ (by omega) hr] at he
        rw [he]
        refine ⟨.bot (.sort rfl), ?_, TShape.WF.bot (n := 0)⟩
        simp only [TShape.bot, Shape.lift_bot]
        exact TShape.Named.bot (.bot (.bot (.sort rfl)))
    · have hl' := onePath_follow_len _ _ _ _ hlTe path es' hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by rw [hEl]; omega)] at hout
      subst hout
      rw [pathStage, pathVal, hEtm, hL1]
      exact (Interp.lift hΔ hM hfcI').mono_val hΔ fun {i _} _ => Valuation.ofList_le hEinp i
    · have hl' := onePath_follow_len _ _ _ _ hlTe path es' hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by rw [hEl]; omega)] at hout
      subst hout
      rw [onePath_leafOf _ _ _ _ hLl, hEtm, hL1, ← hLT]
      exact ⟨TShape.HasType.lift_subject hΔ hfcT hM, .refl (hLT ▸ hlTw)⟩
  have hconst := DT.interp (Γ := Γ) (σ := σ) (ρ := ρ) hT hls hlen (.refl hcsw)
  -- the arguments, each with its input
  obtain ⟨E', hE1, hE2, hE3⟩ : ∃ E' : List (VExpr × TShape), E'.map (·.1) = args ∧
      E'.map (fun p => (p.1.subst σ, p.2)) = L ∧
      ∀ p ∈ E', Interp Δ Γ p.1 σ ρ p.2 ∧ p.2.1 ≤ leafT.1 := by
    refine ⟨(args.take d.params.length).zip ins ++
      (args.drop d.params.length).map (fun x => (x, TShape.bot)), ?_, ?_, fun p hp => ?_⟩
    · rw [List.map_append, List.map_fst_zip (by simp; omega), List.map_map]
      simp [Function.comp_def]
    · rw [← hL, List.map_append, List.map_map, ← his, ← hps]
      congr 1
      · rw [List.zip_map_left]
        simp
      · simp [Function.comp_def]
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨r, hr, e⟩ := List.getElem_of_mem hp
        have hrl : r < d.params.length := by simp at hr; omega
        rw [← e]
        simp only [List.getElem_zip, List.getElem_take]
        exact ⟨hin r hrl, hl0 ▸ Nat.le_succ_of_le (hgM _ (List.getElem_mem _))⟩
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
        exact ⟨.bot, Nat.zero_le _⟩
  have := onePath_interp' hTs' hΔ W (f := .const T.name ls) hlTw hlTnb (indArgTys d T ls) [] []
    E' rfl (by rw [← hLl, ← hE2, List.length_map]) rfl (by rw [hE1]; simpa using hargs) hE3
    (by rw [hE2]; simpa using hconst)
  rwa [hE1] at this

end

/-! ## A constructor at informative inputs -/

theorem lifts_le {Δ : List VExpr} (hΔ : ⊢ Δ) {g : VExpr → TShape} {K : Nat} :
    ∀ {L : List VExpr} {Y : List TShape},
      List.Forall₂ (fun a y => ∃ k, (g a).1 ≤ k ∧ y = ((g a).2.lift k).T) L Y →
      (∀ a ∈ L, (g a).WF Δ ∧ (g a).1 ≤ K) →
      List.Forall₂ (TShape.LE Δ) Y (L.map fun a => ((g a).2.lift K).T)
  | [], [], .nil, _ => .nil
  | a :: _, _ :: _, .cons ⟨k, hk, he⟩ t, h => by
    subst he
    exact .cons ((TShape.lift_le_self hΔ hk (h a (.head _)).1).trans hΔ
      (TShape.LE.le_lift hΔ (h a (.head _)).2 (h a (.head _)).1))
      (lifts_le hΔ t fun b hb => h b (.tail _ hb))

theorem lifts_leE {Δ : List VExpr} (hΔ : ⊢ Δ) {K : Nat} :
    ∀ {L : List (VExpr × TShape)} {Y : List TShape},
      List.Forall₂ (fun a y => ∃ k, a.2.1 ≤ k ∧ y = (a.2.2.lift k).T) L Y →
      (∀ a ∈ L, a.2.WF Δ ∧ a.2.1 ≤ K) →
      List.Forall₂ (TShape.LE Δ) Y (L.map fun a => (a.2.2.lift K).T)
  | [], [], .nil, _ => .nil
  | a :: _, _ :: _, .cons ⟨k, hk, he⟩ t, h => by
    subst he
    exact .cons ((TShape.lift_le_self hΔ hk (h a (.head _)).1).trans hΔ
      (TShape.LE.le_lift hΔ (h a (.head _)).2 (h a (.head _)).1))
      (lifts_leE hΔ t fun b hb => h b (.tail _ hb))

/-- **A constructor application's shape is typed at an approximant of any application of its type
former whose parameters are the constructor's**, for a type with one constructor: the atom at a
code of the fields' telescope, along which the fields are typed and named. -/
theorem ctorCodeX {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    (h1 : T.ctors = [c])
    {es : List (VExpr × TShape)} (hargs : ArgsEq Γ (ctorArgTys d c ls) (es.map (·.1)) (es.map (·.1)))
    (hg : ∀ a ∈ es, Interp Δ Γ a.1 σ ρ a.2)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    {K : Nat} (hK : ∀ a ∈ es, a.2.1 ≤ K)
    (hXw : TShape.WF Δ (Shape.T (n := K+1) (.ctor cn ls ((es.take d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (fun a => a.2.2.lift K)))))
    {Γ₂ : List VExpr} {σ₂ ρ₂} (W₂ : SubstEq Δ σ₂ σ₂ Γ₂) {args₂ : List VExpr}
    (hargs₂ : ArgsEq Γ₂ (indArgTys d T ls) args₂ args₂)
    (hpar : (args₂.take d.params.length).map (·.subst σ₂) = (es.take d.params.length).map (·.1.subst σ))
    (hin₂ : ∀ r (hr : r < d.params.length),
      Interp Δ Γ₂ (args₂[r]'(by have := hargs₂.1; simp at this; omega)) σ₂ ρ₂
        (es[r]'(by have := hargs.1; simp at this; omega)).2) :
    ∃ Dc, Interp Δ Γ₂ (.appN (.const T.name ls) args₂) σ₂ ρ₂ Dc ∧
      Dc.HasType Δ .type ∧
      Dc.Slot Δ ((VExpr.appN (.const T.name ls) args₂).subst σ₂)
        (.appN (.const cn ls) (es.map (·.1.subst σ)))
        (Shape.T (n := K+1) (.ctor cn ls ((es.take d.params.length).map (·.1.subst σ))
          ((es.drop d.params.length).map (·.1.subst σ))
          ((es.drop d.params.length).map (fun a => a.2.2.lift K)))) := by
  have hLσ : ArgsEq Δ (ctorArgTys d c ls) (es.map (·.1.subst σ)) (es.map (·.1.subst σ)) := by
    simpa [List.map_map, Function.comp_def] using hargs.subst hΔ W
  have hT := hc.1.ind
  have hal : es.length = d.params.length + c.fields.length := by simpa using hargs.1
  have hgw : ∀ a ∈ es, a.2.WF Δ := fun a ha => (hg a ha).wf
  obtain ⟨fc, inps, hfcI, hfcT, hinps, hch⟩ := fieldCodeE hc hls hlen hΔ W hargs hg hdom
  have hMk : ∀ a ∈ es, a.2.1 ≤ max fc.1 K := fun a ha => Nat.le_trans (hK a ha) (Nat.le_max_right ..)
  have hpl₂ : d.params.length ≤ args₂.length := by have := hargs₂.1; simp at this; omega
  have hprefix : ∀ r ≤ d.params.length,
      (args₂.take r).map (·.subst σ₂) = (es.take r).map (·.1.subst σ) := by
    intro r hr
    have := congrArg (List.take r) hpar
    rwa [← List.map_take, List.take_take, Nat.min_eq_left hr, ← List.map_take, List.take_take,
      Nat.min_eq_left hr] at this
  have hat : ∀ r (hr : r < d.params.length),
      (args₂[r]'(by omega)).subst σ₂ = (es[r]'(by omega)).1.subst σ := by
    intro r hr
    have := congrArg (·[r]?) hpar
    simp only [List.getElem?_map, List.getElem?_take, ite_eq_left hr,
      List.getElem?_eq_getElem (show r < args₂.length by omega),
      List.getElem?_eq_getElem (show r < es.length by omega), Option.map_some] at this
    exact Option.some.inj this
  have htk : (indArgTys d T ls).take d.params.length = (ctorArgTys d c ls).take d.params.length := by
    simp [indArgTys, ctorArgTys, List.map_append]
  have hDI := indApp_interpX hc hls hlen h1 hΔ W₂ hargs₂ (ins := (es.take d.params.length).map (·.2))
    (by simp; omega)
    (fun r hr => by simpa using hin₂ r hr)
    (fun r hr => by
      obtain ⟨a, h1', h2', h3'⟩ := hdom r (by omega)
      have e1 : teleCtx (indArgTys d T ls) r = teleCtx (ctorArgTys d c ls) r := by
        simp only [teleCtx]
        rw [show (indArgTys d T ls).take r = ((indArgTys d T ls).take d.params.length).take r by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hr)], htk, List.take_take,
          Nat.min_eq_left (Nat.le_of_lt hr)]
      have e2 : teleEntry (indArgTys d T ls) r = teleEntry (ctorArgTys d c ls) r := by
        simp only [teleEntry]
        rw [show (indArgTys d T ls)[r]? = ((indArgTys d T ls).take d.params.length)[r]? by
          rw [List.getElem?_take, ite_eq_left hr], htk, List.getElem?_take, ite_eq_left hr]
      refine ⟨a, ?_, h2', ?_⟩
      · rw [e1, e2, hprefix r (Nat.le_of_lt hr), ← List.map_take, List.take_take,
          Nat.min_eq_left (Nat.le_of_lt hr)]
        exact h1'
      · rw [e2, hprefix r (Nat.le_of_lt hr), hat r hr]
        simpa using h3')
    (by rw [hprefix _ (Nat.le_refl _)]; exact hfcI) hfcT (Nat.le_max_left ..)
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact hMk a (List.mem_of_mem_take ha))
  generalize hAs : args₂.map (·.subst σ₂) = As at hDI
  generalize hM : max fc.1 K = M at hDI hMk
  have hfcM : fc.1 ≤ M := hM ▸ Nat.le_max_left ..
  have hfc'T : (fc.lift M).HasType Δ .type := TShape.HasType.lift_subject hΔ hfcT hfcM
  have hfcle : fc.LE Δ (fc.lift M) := TShape.LE.le_lift hΔ hfcM (TShape.HasType.wf hfcT).1
  have hp' : ArgsEq Δ (indArgTys d T ls) As As := by
    rw [← hAs]; simpa [List.map_map, Function.comp_def] using hargs₂.subst hΔ W₂
  have hAtake : As.take d.params.length = (es.take d.params.length).map (·.1.subst σ) := by
    rw [← hAs, ← List.map_take]; exact hpar
  have hlI := hT.argsEq hls hlen hp'
  have hwDc := TShape.indAtomF_wf hlI (TShape.HasType.wf hfc'T).1
  refine ⟨_, hDI, .ind hwDc (fun _ _ _ => Bool.le_true _) hfc'T, ?_,
    ⟨hwDc.1, ⟨ls, _, hlI, .inl ?_⟩, (TShape.HasType.wf hfc'T).1⟩⟩
  rotate_left
  · rw [VExpr.subst_appN, hAs]; rfl
  have hty : TShape.HasType Δ (Shape.T (n := K+1) (.ctor cn ls
      ((es.take d.params.length).map (·.1.subst σ)) ((es.drop d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (fun a => a.2.2.lift K))))
      (TShape.indAtomF T.name ls As (fc.lift M)) := by
    refine .ctor hXw hwDc hfc'T hc rfl (fun _ _ => ⟨forall₂_equiv_refl ls, ?_⟩) hrel
    rw [hAtake, List.map_take]
    exact CtorLabelEq.params (hc.argsEq hls hlen hLσ) hc
  have hinl := Lean4Lean.List.Forall₂.length_eq hinps
  obtain ⟨Q, hQ⟩ := finite_choice (α := TShape) (P := fun i q => ∀ (y : TShape) (l : VExpr),
      ((es.drop d.params.length).map (fun a => (a.2.2.lift K).T))[i]? = some y →
      ((es.drop d.params.length).map (·.1.subst σ))[i]? = some l →
      TShape.Reach Δ (c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ))) [] (fc.lift M)
        (((es.drop d.params.length).map (·.1.subst σ)).take i)
        (((es.drop d.params.length).map (fun a => (a.2.2.lift K).T)).take i) q ∧
      TShape.Named Δ q.dom y l ∧
      (y.2 ≠ .bot → q.DomAt Δ (c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ))
        (((es.drop d.params.length).map (·.1.subst σ)).take i))))
    c.fields.length fun i hi => by
      have hia : i < (es.drop d.params.length).length := by simp; omega
      obtain ⟨inp, hinp⟩ : ∃ inp, inps[i]? = some inp :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨k, hk, hie⟩ : ∃ k, (es.drop d.params.length)[i].2.1 ≤ k ∧
          inp = ((es.drop d.params.length)[i].2.2.lift k).T := by
        exact List.Forall₂.of_getElem? hinps (List.getElem?_eq_getElem hia) hinp
      obtain ⟨l, hl⟩ : ∃ l, ((es.drop d.params.length).map (·.1.subst σ))[i]? = some l :=
        ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
      obtain ⟨q₀, hR, hN, hD⟩ := hch i inp l hinp hl
      have hga : (es.drop d.params.length)[i].2.WF Δ :=
        hgw _ (List.mem_of_mem_drop (List.getElem_mem hia))
      have hgK : (es.drop d.params.length)[i].2.1 ≤ K :=
        hK _ (List.mem_of_mem_drop (List.getElem_mem hia))
      -- the code at the bigger field code
      obtain ⟨q, hRq, hNq, hDq⟩ : ∃ q, TShape.Reach Δ
          (c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ))) [] (fc.lift M)
          (((es.drop d.params.length).map (·.1.subst σ)).take i) (inps.take i) q ∧
          TShape.Named Δ q.dom inp l ∧ (inp.2 ≠ .bot → q.DomAt Δ
            (c.fieldTy ls ((es.take d.params.length).map (·.1.subst σ))
              (((es.drop d.params.length).map (·.1.subst σ)).take i))) := by
        cases i with
        | zero =>
          cases hR.nil_eq
          have hd := TShape.dom_mono hΔ hfcle hfc'T
          refine ⟨_, .nil, hN.mono_r hΔ hd.1 hd.2, fun hb => ?_⟩
          obtain ⟨_, A, B, d₀, g₀, he⟩ := TShape.isPi_of_named_dom hΔ hb hN.hasType
          subst he
          exact TShape.DomAt.of_le hfcle (hD hb)
        | succ j =>
          have hne : ((es.drop d.params.length).map (·.1.subst σ)).take (j+1) ≠ [] := by
            intro h0; rw [List.take_eq_nil_iff] at h0
            rcases h0 with h0 | h0
            · cases h0
            · simp at h0; omega
          exact ⟨q₀, hR.mono_code hΔ hne hfcle (TShape.HasType.wf hfc'T).1, hN, hD⟩
      refine ⟨q, fun y l' hy hl' => ?_⟩
      rw [hl] at hl'; cases hl'
      have hy' : y = ((es.drop d.params.length)[i].2.2.lift K).T := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hia] at hy
        exact (Option.some.inj hy).symm
      subst hy'
      refine ⟨hRq.mono_inp hΔ ?_, ?_, fun hb => hDq fun h => hb ?_⟩
      · -- the field approximants are above the path's inputs
        refine Forall₂.take' i (lifts_leE hΔ hinps fun a ha => ?_)
        exact ⟨hgw a (List.mem_of_mem_drop ha), hK a (List.mem_of_mem_drop ha)⟩
      · rw [hie] at hN hNq
        exact (hNq.lower_subject hΔ (x := (es.drop d.params.length)[i].2) hk rfl).lift_subject
          hΔ hgK
      · rw [hie] at h
        have h' : (es.drop d.params.length)[i].2.2.lift k = Shape.bot := h
        have hb' := Shape.WF.eq_bot_of_isBot hga ((Shape.lift_isBot hk).1 (by rw [h']; cases k <;> trivial))
        show Shape.lift K _ = _
        rw [hb']; exact Shape.lift_bot
  have hqs {i q} (hq : ((List.range c.fields.length).map Q)[i]? = some q) :
      i < c.fields.length ∧ q = Q i := by
    rw [List.getElem?_map] at hq
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hq
    have := List.getElem?_eq_some_iff.1 hj
    obtain ⟨h1, h2⟩ := this
    simp only [List.length_range, List.getElem_range] at h1 h2
    subst h2; exact ⟨h1, rfl⟩
  have hfx : (Shape.T (n := K+1) (.ctor cn ls ((es.take d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (fun a => a.2.2.lift K)))).fields =
      (es.drop d.params.length).map (fun a => (a.2.2.lift K).T) := by
    simp only [TShape.fields, List.map_map]; rfl
  refine .ind (qs := (List.range c.fields.length).map Q) hty hXw
    (by rw [hfx]; simp; omega) ?_ ?_ (fun t ht => ?_)
  rotate_left 2
  · cases ht
    have := TShape.ProjNamed.of_label (k := K)
      (fv := (es.drop d.params.length).map (fun (a : VExpr × TShape) => a.2.2.lift K)) (hc.argsEq hls hlen hLσ)
    rwa [List.take_append_drop, ← List.map_take, ← List.map_drop] at this
  · intro cn' ls' ps' d' t' T' c' he hcs' h1' i y q l hy hq hl
    simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcs'
    obtain ⟨hi, rfl⟩ := hqs hq
    rw [hfx] at hy ⊢
    obtain ⟨hR, -, hD⟩ := hQ i hi y l hy hl
    exact ⟨hR, hD⟩
  · intro cn' ls' ps' d' t' T' c' he hcs' h1' i y q l hy hq hl
    simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcs'
    obtain ⟨hi, rfl⟩ := hqs hq
    rw [hfx] at hy
    exact (hQ i hi y l hy hl).2.1

/-- **A constructor application's shape is typed at an approximant of the constructor's result**,
with its fields along a code of the field telescope when the type is a structure. -/
theorem ctorLeaf_codeE {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {es : List (VExpr × TShape)} (hargs : ArgsEq Γ (ctorArgTys d c ls) (es.map (·.1)) (es.map (·.1)))
    (hg : ∀ a ∈ es, Interp Δ Γ a.1 σ ρ a.2)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    {K : Nat} (hK : ∀ a ∈ es, a.2.1 ≤ K)
    (hXw : TShape.WF Δ (Shape.T (n := K+1) (.ctor cn ls ((es.take d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (·.1.subst σ))
      ((es.drop d.params.length).map (fun a => a.2.2.lift K))))) :
    ∃ Dc, Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (Subst.dflt.consList (es.map (·.1.subst σ))) (Valuation.ofList (es.map (·.2))) Dc ∧
      Dc.HasType Δ .type ∧
      Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
        (Subst.dflt.consList (es.map (·.1.subst σ)))) (.appN (.const cn ls) (es.map (·.1.subst σ)))
        (Shape.T (n := K+1) (.ctor cn ls ((es.take d.params.length).map (·.1.subst σ))
          ((es.drop d.params.length).map (·.1.subst σ))
          ((es.drop d.params.length).map (fun a => a.2.2.lift K)))) := by
  have hLσ : ArgsEq Δ (ctorArgTys d c ls) (es.map (·.1.subst σ)) (es.map (·.1.subst σ)) := by
    simpa [List.map_map, Function.comp_def] using hargs.subst hΔ W
  have hXw' := hXw
  rw [List.map_take, List.map_drop] at hXw'
  -- not a structure: the atom
  match h1 : T.ctors with
  | [c'] =>
    have e : c = c' := by
      have := hc.1.mem; rw [h1] at this; exact List.mem_singleton.1 this
    subst e
    have hal : es.length = d.params.length + c.fields.length := by simpa using hargs.1
    have hlenr : (ctorResArgs d c ls).length = (indArgTys d T ls).length := by
      simp [ctorResArgs, hc.1.indLen]
    have hall : ArgsEq (ctorArgTys d c ls).reverse (indArgTys d T ls) (ctorResArgs d c ls)
        (ctorResArgs d c ls) := ⟨hlenr, hlenr, by rw [indArgTys_reverse]; exact hc.1.res hls hlen⟩
    have hgw : ∀ a ∈ es, a.2.WF Δ := fun a ha => (hg a ha).wf
    have hxw : ∀ x ∈ es.map (·.2), x.WF Δ := fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hgw a ha
    have hb2 : (VExpr.bvars d.params.length c.fields.length).map
        (vslot (Valuation.ofList (es.map (·.2)))) = (es.take d.params.length).map (·.2) := by
      rw [vslot_ofList_bvars _ (by simp [hal]), List.map_take]
    refine ctorCodeX hΔ W hc hls hlen hrel h1 hargs hg hdom hK hXw hLσ.2.2 hall ?_ ?_
    · have := ctorResArgs_take hc hls hlen (ls := ls) (args := es.map (·.1.subst σ)) (by simp [hal])
      rw [List.map_take, List.map_take]; exact this
    · intro r hr
      have hrb : r < (VExpr.bvars d.params.length c.fields.length).length := by
        simp [VExpr.bvars]; omega
      have e1 : (ctorResArgs d c ls)[r]'(by simp [ctorResArgs]; omega) =
          (VExpr.bvars d.params.length c.fields.length)[r] := by
        simp only [ctorResArgs]; rw [List.getElem_append_left hrb]
      have e2 := congrArg (·[r]?) hb2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hrb, List.getElem?_take, ite_eq_left hr,
        List.getElem?_eq_getElem (show r < es.length by omega), Option.map_some,
        Option.some.injEq] at e2
      rw [e1, ← e2]
      have hj : (VExpr.bvars d.params.length c.fields.length)[r] =
          .bvar (d.params.length - 1 - r + c.fields.length) := by
        simp [VExpr.bvars, List.getElem_reverse]
      rw [hj]
      have hjl : d.params.length - 1 - r + c.fields.length < (ctorArgTys d c ls).reverse.length := by
        simp; omega
      obtain ⟨A, hlk⟩ := Lookup.exists_of_lt hjl
      exact .bvar hlk (.refl (Valuation.ofList_wf hxw hlk))
  | [] | _ :: _ :: _ =>
    obtain ⟨D, hDI, hDT, hDS⟩ := ctorLeaf_bot hc hls hlen hΔ hLσ hrel
      (fv := (es.drop d.params.length).map (fun (a : VExpr × TShape) => a.2.2.lift K))
      (fun h => by simp_all) hXw'
    rw [← List.map_take, ← List.map_drop] at hDS
    exact ⟨D, hDI _, hDT, hDS⟩

/-- **A constructor application's shape is typed at an approximant of the constructor's result**,
with its fields along a code of the field telescope when the type is a structure. -/
theorem ctorLeaf_code {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {args : List VExpr} (hargs : ArgsEq Γ (ctorArgTys d c ls) args args) {g : VExpr → TShape}
    (hg : ∀ a ∈ args, Interp Δ Γ a σ ρ (g a))
    (hdom : ∀ r (hr : r < args.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))
        (Valuation.ofList ((args.take r).map g)) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))) (args[r].subst σ) (g args[r]))
    {K : Nat} (hK : ∀ a ∈ args, (g a).1 ≤ K)
    (hXw : TShape.WF Δ (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (fun a => (g a).2.lift K))))) :
    ∃ Dc, Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (Subst.dflt.consList (args.map (·.subst σ))) (Valuation.ofList (args.map g)) Dc ∧
      Dc.HasType Δ .type ∧
      Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
        (Subst.dflt.consList (args.map (·.subst σ)))) (.appN (.const cn ls) (args.map (·.subst σ)))
        (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (fun a => (g a).2.lift K)))) := by
  have h := ctorLeaf_codeE hΔ W hc hls hlen hrel (es := args.map fun a => (a, g a))
    (by simpa [List.map_map, Function.comp_def] using hargs) (by simpa using hg)
    (fun r hr => by simpa [List.map_map, Function.comp_def] using hdom r (by simpa using hr))
    (K := K) (by simpa using hK) (by simpa [List.map_map, Function.comp_def] using hXw)
  simpa [List.map_map, Function.comp_def] using h

/-- `ctorCodeX`, with each argument's input given by a function. -/
theorem ctorCode {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    (h1 : T.ctors = [c]) {args : List VExpr} (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    {g : VExpr → TShape} (hg : ∀ a ∈ args, Interp Δ Γ a σ ρ (g a))
    (hdom : ∀ r (hr : r < args.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))
        (Valuation.ofList ((args.take r).map g)) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))) (args[r].subst σ) (g args[r]))
    {K : Nat} (hK : ∀ a ∈ args, (g a).1 ≤ K)
    (hXw : TShape.WF Δ (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (fun a => (g a).2.lift K)))))
    {Γ₂ : List VExpr} {σ₂ ρ₂} (W₂ : SubstEq Δ σ₂ σ₂ Γ₂) {args₂ : List VExpr}
    (hargs₂ : ArgsEq Γ₂ (indArgTys d T ls) args₂ args₂)
    (hpar : (args₂.take d.params.length).map (·.subst σ₂) = (args.take d.params.length).map (·.subst σ))
    (hin₂ : ∀ r (h₂ : r < args₂.length) (h : r < args.length), r < d.params.length →
      Interp Δ Γ₂ args₂[r] σ₂ ρ₂ (g args[r])) :
    ∃ Dc, Interp Δ Γ₂ (.appN (.const T.name ls) args₂) σ₂ ρ₂ Dc ∧
      Dc.HasType Δ .type ∧
      Dc.Slot Δ ((VExpr.appN (.const T.name ls) args₂).subst σ₂)
        (.appN (.const cn ls) (args.map (·.subst σ)))
        (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (fun a => (g a).2.lift K)))) := by
  have hal : args.length = d.params.length + c.fields.length := by simpa using hargs.1
  have hal₂ : args₂.length = d.params.length + T.indices.length := by simpa using hargs₂.1
  have h := ctorCodeX hΔ W hc hls hlen hrel h1 (es := args.map fun a => (a, g a))
    (by simpa [List.map_map, Function.comp_def] using hargs) (by simpa using hg)
    (fun r hr => by simpa [List.map_map, Function.comp_def] using hdom r (by simpa using hr))
    (K := K) (by simpa using hK) (by simpa [List.map_map, Function.comp_def] using hXw) W₂ hargs₂
    (by simpa [List.map_map, Function.comp_def] using hpar)
    (fun r hr => by simpa using hin₂ r (by omega) (by omega) hr)
  simpa [List.map_map, Function.comp_def] using h

/-- **A constructor applied to arguments with typed approximants** has the constructor shape at
the arguments' labels and those approximants among its approximants, when its instance is
informative. Each argument's approximant is given hereditarily typed at a code of its telescope
entry read at the arguments before it. -/
theorem ctorApp_interp {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
    {args : List VExpr} {g : VExpr → TShape}
    (heta : ¬IsEtaCtor cn ∨ ∃ a ∈ args.drop d.params.length, ¬(g a).2.IsBot)
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    (hg : ∀ a ∈ args, Interp Δ Γ a σ ρ (g a))
    (hdom : ∀ r (hr : r < args.length), ∃ a,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))
        (Valuation.ofList ((args.take r).map g)) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))) (args[r].subst σ) (g args[r])) :
    ∃ K fv, Interp Δ Γ (.appN (.const cn ls) args) σ ρ
        (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
          ((args.drop d.params.length).map (·.subst σ)) fv)) ∧
      (∀ x ∈ fv, x.WF Δ) ∧
      List.Forall₂ (fun a x => (g a).LE Δ x.T) (args.drop d.params.length) fv ∧
      ∃ Dc, Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (Subst.dflt.consList (args.map (·.subst σ))) (Valuation.ofList (args.map g)) Dc ∧
        Dc.HasType Δ .type ∧
        Dc.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
          (Subst.dflt.consList (args.map (·.subst σ)))) (.appN (.const cn ls) (args.map (·.subst σ)))
          (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
            ((args.drop d.params.length).map (·.subst σ)) fv)) ∧
      (T.ctors = [c] → ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ → ∀ {args₂ : List VExpr},
        ArgsEq Γ₂ (indArgTys d T ls) args₂ args₂ →
        (args₂.take d.params.length).map (·.subst σ₂) = (args.take d.params.length).map (·.subst σ) →
        (∀ r (h₂ : r < args₂.length) (h : r < args.length), r < d.params.length →
          Interp Δ Γ₂ args₂[r] σ₂ ρ₂ (g args[r])) →
        ∃ Dc, Interp Δ Γ₂ (.appN (.const T.name ls) args₂) σ₂ ρ₂ Dc ∧ Dc.HasType Δ .type ∧
          Dc.Slot Δ ((VExpr.appN (.const T.name ls) args₂).subst σ₂)
            (.appN (.const cn ls) (args.map (·.subst σ)))
            (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
              ((args.drop d.params.length).map (·.subst σ)) fv))) := by
  have hTs : ⊢ (ctorArgTys d c ls).reverse := hc.tele' hls
  have hgw : ∀ a ∈ args, (g a).WF Δ := fun a ha => (hg a ha).wf
  have hK : ∀ a ∈ args, (g a).1 ≤ (args.map fun a => (g a).1).foldr max 0 :=
    fun a ha => le_foldr_max (fun a => (g a).1) ha
  generalize (args.map fun a => (g a).1).foldr max 0 = K at hK
  have hfvw : ∀ x ∈ (args.drop d.params.length).map (fun a => (g a).2.lift K), x.WF Δ := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have ha' := List.mem_of_mem_drop ha
    exact (Shape.lift_wf (hK a ha')).2 (hgw a ha')
  have hlab := hc.argsEq hls hlen (hargs.subst hΔ W)
  rw [← List.map_take, ← List.map_drop] at hlab
  have hXw : TShape.WF Δ (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (fun a => (g a).2.lift K)))) :=
    ⟨hlab.refl_l, by simp, hfvw, heta.elim .inr fun ⟨a, ha, hnb⟩ =>
      .inl ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩,
        fun h => hnb ((Shape.lift_isBot (hK a (List.mem_of_mem_drop ha))).1 h)⟩⟩
  have hXnb : ¬ (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (fun a => (g a).2.lift K)))).2.IsBot := id
  obtain ⟨Dc, hDcI, hDcT, hDcS⟩ := ctorLeaf_code hΔ W hc hls hlen hrel hargs hg hdom hK hXw
  have hcode := fun h1 {Γ₂ σ₂ ρ₂} W₂ {args₂} hargs₂ hpar hin₂ =>
    ctorCode (Γ₂ := Γ₂) (σ₂ := σ₂) (ρ₂ := ρ₂) (args₂ := args₂) hΔ W hc hls hlen hrel h1 hargs hg
      hdom hK hXw W₂ hargs₂ hpar hin₂
  generalize hX : Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (fun a => (g a).2.lift K))) = X at hXw hXnb hDcS hcode
  have hXl : X.1 = K + 1 := by rw [← hX]
  have hgl : ∀ a ∈ args, (g a).WF Δ ∧ (g a).1 ≤ X.1 :=
    fun a ha => ⟨hgw a ha, hXl ▸ Nat.le_succ_of_le (hK a ha)⟩
  have hargsσ : ArgsEq Δ (ctorArgTys d c ls) ([] ++ (args.map fun a => (a.subst σ, g a)).map (·.1))
      ([] ++ (args.map fun a => (a.subst σ, g a)).map (·.1)) := by
    simpa [Function.comp_def] using hargs.subst hΔ W
  obtain ⟨hw, hcT⟩ := onePath_spec hTs _ [] [] (args.map fun a => (a.subst σ, g a)) X rfl
    (by simp [hargs.1]) rfl hΔ hargsσ
    (fun p hp => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact hgl a ha) hXw hXnb
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ (Rs := ctorArgTys d c ls) (pre := [])
    (f := (·.subst σ)) (leaf := X) hargs.1 hgl
  have hXent : X.entries = [] := by rw [← hX]; rfl
  have hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) (onePath (ctorArgTys d c ls) [] (args.map fun a => (a.subst σ, g a)) X) := by
    refine CurriedI.of_paths hcT fun path out hf hl => ?_
    have hl' := onePath_follow_len _ _ _ _ hXent path out hf
    have hout := onePath_follow_prefix hf hl'
    rw [List.take_of_length_le (by have := hargs.1; omega)] at hout
    subst hout
    rw [onePath_leafOf _ _ _ _ (by simp [hargs.1]), hEtm, List.nil_append, List.nil_append]
    subst hX
    refine .inr ⟨hrel, K, ls, _, _, _, rfl, ?_, hfvw, ?_⟩
    · rw [← List.map_take, ← List.map_drop]; exact hlab.refl_l
    · have h1 := Forall₂.drop d.params.length hEinp
      rw [← List.map_drop] at h1
      refine Forall₂.map_left_iff.2 ?_
      have h2 := Forall₂.map_left_iff.1 h1
      exact Forall₂.imp h2 fun a ha y _ hy =>
        (TShape.lift_le_self hΔ (hK a (List.mem_of_mem_drop ha))
          (hgw a (List.mem_of_mem_drop ha))).trans hΔ hy
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r a => ∀ hr : r < args.length,
      Interp Δ (teleCtx (ctorArgTys d c ls) r) (teleEntry (ctorArgTys d c ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))
        (Valuation.ofList ((args.take r).map g)) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))) (args[r].subst σ) (g args[r]))
    args.length fun r hr => by
      obtain ⟨a, ha⟩ := hdom r hr; exact ⟨a, fun _ => ha⟩
  have hstage {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (ctorArgTys d c ls) []
      (args.map fun a => (a.subst σ, g a)) X).take pre.length) :
      pathStage pre = Subst.dflt.consList ((args.take pre.length).map (·.subst σ)) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathStage, List.map_take, hEtm, ← List.map_take]
  have hval {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (ctorArgTys d c ls) []
      (args.map fun a => (a.subst σ, g a)) X).take pre.length) (i : Nat) :
      (Valuation.ofList ((args.take pre.length).map g) i).LE Δ (pathVal pre i) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathVal, List.map_take, List.map_take]
    exact Valuation.ofList_le (Forall₂.take' r hEinp) i
  have hconst : Interp Δ Γ (.const cn ls) σ ρ
      (onePath (ctorArgTys d c ls) [] (args.map fun a => (a.subst σ, g a)) X) := by
    refine .ctorConst (dom := fun path => D (path.length - 1)) (dcod := fun _ => Dc) hc hδ hi hls
      hlen hcs hw (fun path pre e hf => ?_) (fun path pre e hf => ?_) (fun path es hf hl => ?_)
      (fun path es hf hl => ?_) (.refl hw)
    rotate_left 2
    · have hl' := onePath_follow_len _ _ _ _ hXent path es hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by rw [hEl]; have := hargs.1; simp at hl this ⊢; omega)] at hout
      subst hout
      rw [pathStage, pathVal, hEtm]
      exact hDcI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hEinp i
    · have hl' := onePath_follow_len _ _ _ _ hXent path es hf
      have hout := onePath_follow_prefix hf hl'
      rw [List.take_of_length_le (by rw [hEl]; have := hargs.1; simp at hl this ⊢; omega)] at hout
      subst hout
      rw [onePath_leafOf _ _ _ _ (by simp [hargs.1]), pathStage, hEtm]
      exact ⟨hDcT, hDcS⟩
    · obtain ⟨hr, h1, -, hp⟩ := onePath_follow_snoc hXent hf
      rw [hp, Nat.add_sub_cancel, hstage h1]
      exact ((hD pre.length (by omega)) (by omega)).1.mono_val hΔ fun i _ _ => hval h1 i
    · obtain ⟨hr, h1, h2, hp⟩ := onePath_follow_snoc hXent hf
      rw [hp, Nat.add_sub_cancel, hstage h1]
      obtain ⟨-, hty, hsl⟩ := (hD pre.length (by omega)) (by omega)
      obtain ⟨htm, k, hk, hinp⟩ := hEr pre.length hr (by omega)
      rw [h2, htm, hinp]
      exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans (hgl _ (List.getElem_mem _)).2 hk), hsl.2⟩
  have := onePath_interp hTs hΔ W hXw hXnb (ctorArgTys d c ls) [] [] args rfl hargs.1 rfl
    (by simpa using hargs) (fun a ha => ⟨hg a ha, (hgl a ha).2⟩) (by simpa using hconst)
  subst hX
  refine ⟨K, _, by simpa using this, hfvw, forall₂_map_right.2 (Forall₂.of_refl fun a ha => ?_),
    Dc, hDcI, hDcT, hDcS, fun h1 _ _ _ W₂ _ hargs₂ hpar hin₂ => hcode h1 W₂ hargs₂ hpar hin₂⟩
  exact TShape.LE.le_lift hΔ (hK a (List.mem_of_mem_drop ha)) (hgw a (List.mem_of_mem_drop ha))

/-! ## Variables' slots as inputs -/

theorem exists_lookup : ∀ {Γ : List VExpr} {i : Nat}, i < Γ.length → ∃ A, Lookup Γ i A
  | _ :: _, 0, _ => ⟨_, .zero⟩
  | _ :: Γ, i + 1, h => let ⟨_, h'⟩ := exists_lookup (Γ := Γ) (i := i) (by simpa using h); ⟨_, .succ h'⟩

theorem teleCtx_succ {Ts : List VExpr} {r : Nat} (hr : r < Ts.length) :
    teleCtx Ts (r + 1) = teleEntry Ts r :: teleCtx Ts r := by
  unfold teleCtx teleEntry
  rw [List.take_add_one, List.getElem?_eq_getElem hr]
  simp

theorem teleCtx_wf {Ts : List VExpr} (hTs : ⊢ Ts.reverse) (r : Nat) : ⊢ teleCtx Ts r := by
  have : Ts.reverse = (Ts.drop r).reverse ++ (Ts.take r).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [this] at hTs
  exact onCtx_append_right hTs

theorem consList_take_map_lt {L : List VExpr} {f : VExpr → VExpr} {r i : Nat} (hr : r ≤ L.length)
    (hi : i < r) :
    Subst.dflt.consList ((L.take r).map f) i = f (L[r - 1 - i]'(by omega)) := by
  rw [Subst.consList_lt _ _ _ (by simp; omega)]
  simp [List.getElem_reverse]; congr 2; omega

theorem ofList_take_map_lt {L : List VExpr} {g : VExpr → TShape} {r i : Nat} (hr : r ≤ L.length)
    (hi : i < r) :
    Valuation.ofList ((L.take r).map g) i = g (L[r - 1 - i]'(by omega)) := by
  simp only [Valuation.ofList]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp [List.getElem_reverse]; congr 2; omega

/-- **The telescope entry's code at a variable argument**, read off the admissible stage through a
lift of the entry's context into the stage's. -/
theorem dom_of_lift {Δ Γ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ) {Ts L : List VExpr}
    (hTs : ⊢ Ts.reverse) (hL : L.length = Ts.length) {r : Nat} (hr : r < Ts.length) {l : Lift}
    (WΨ : Ctx.Lift' l (teleCtx Ts (r + 1)) Γ)
    (hbv : ∀ i, i ≤ r → L[r - i]? = some (.bvar (l.liftVar i)))
    (hty : ∀ {i A}, Lookup Γ i A → TypedAt Γ A .type) {g : VExpr → TShape}
    (hg : ∀ v, g (.bvar v) = ρ v) :
    ∃ a, Interp Δ (teleCtx Ts r) (teleEntry Ts r)
        (Subst.dflt.consList ((L.take r).map (·.subst σ)))
        (Valuation.ofList ((L.take r).map (g))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry Ts r).subst (Subst.dflt.consList ((L.take r).map (·.subst σ))))
        ((L[r]'(by omega)).subst σ) (g (L[r]'(by omega))) := by
  have hΨA := teleCtx_wf hTs (r + 1)
  rw [teleCtx_succ hr] at WΨ hΨA
  have hlenΨ : (teleCtx Ts r).length = r := by simp [teleCtx]; omega
  have hb0 := hbv 0 (Nat.zero_le _)
  rw [Nat.sub_zero, List.getElem?_eq_getElem (by omega)] at hb0
  have hb0 := Option.some.inj hb0
  have := Adm.slot_at hAdm hΨA WΨ (τ := Subst.dflt.consList ((L.take r).map (·.subst σ)))
    (ρ' := Valuation.ofList ((L.take r).map (g)))
    (fun i hi => by
      rw [hlenΨ] at hi
      rw [consList_take_map_lt (by omega) hi]
      have := hbv (i + 1) (by omega)
      rw [show r - (i + 1) = r - 1 - i by omega, List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this]; rfl)
    (fun i hi => by
      rw [hlenΨ] at hi
      rw [ofList_take_map_lt (by omega) hi]
      have := hbv (i + 1) (by omega)
      rw [show r - (i + 1) = r - 1 - i by omega, List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this, hg]
      obtain ⟨_, hlk⟩ := exists_lookup (Γ := teleEntry Ts r :: teleCtx Ts r) (i := i + 1)
        (by simp [hlenΨ]; omega)
      exact .refl (hAdm.wf (hlk.weak' WΨ)))
    (hty (Lookup.zero.weak' WΨ))
  rw [hb0, hg]
  exact this

/-! ## The iota rule's binders -/

theorem liftTele'_take (l : Lift) : ∀ (Fs : List VExpr) (k : Nat),
    (liftTele' l Fs).take k = liftTele' l (Fs.take k)
  | [], _ => by simp [liftTele']
  | _ :: _, 0 => by simp [liftTele']
  | F :: Fs, k + 1 => by simp [liftTele', liftTele'_take l.cons Fs k]

theorem Lift.cons_consN (l : Lift) : ∀ k, l.cons.consN k = l.consN (k + 1)
  | 0 => rfl
  | k + 1 => congrArg Lift.cons (Lift.cons_consN l k)

theorem Ctx.Lift'.consN_tele : ∀ (Fs : List VExpr) {l : Lift} {Ψ Ψ' : List VExpr},
    Ctx.Lift' l Ψ Ψ' →
    Ctx.Lift' (l.consN Fs.length) (Fs.reverse ++ Ψ) ((liftTele' l Fs).reverse ++ Ψ')
  | [], _, _, _, h => h
  | F :: Fs, l, Ψ, Ψ', h => by
    have := Ctx.Lift'.consN_tele Fs (l := l.cons) (Ψ := F :: Ψ) (Ψ' := F.lift' l :: Ψ') (.cons h)
    rw [Lift.cons_consN] at this
    simpa [liftTele'] using this

section
variable {d : VInductDecl} {c : VConstructor} {ls : List VLevel}

theorem iotaCtx_rev :
    ((iotaCtx d c).map (·.instL ls)).reverse =
      (liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))))).reverse ++
      ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).reverse := by
  rw [iotaCtx_instL, List.reverse_append]

/-- A prefix of the recursor's binders lifts into the iota rule's binders. -/
theorem iotaCtx_lift_prefix {r : Nat} (hr : r < recNB d) :
    Ctx.Lift' (Lift.skipN .refl (c.fields.length + recNB d - (r + 1)))
      (((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).take (r + 1)).reverse
      ((iotaCtx d c).map (·.instL ls)).reverse := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  generalize hBB : (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) = BB
  generalize hLF : liftTele (d.allTypes.length + d.allCtors.length)
    (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls)))) = LF
  have hBl : BB.length = recNB d := by rw [← hBB]; simp [hB]
  have hLl : LF.length = c.fields.length := by rw [← hLF]; simp
  have e : ((iotaCtx d c).map (·.instL ls)).reverse =
      (LF.reverse ++ (BB.drop (r + 1)).reverse) ++ (BB.take (r + 1)).reverse := by
    rw [iotaCtx_instL, hBB, hLF, List.reverse_append, List.append_assoc]
    congr 1; rw [← List.reverse_append, List.take_append_drop]
  rw [e]
  have := Ctx.Lift'.skipN_append (Ctx.Lift'.refl (Γ := (BB.take (r + 1)).reverse))
    (LF.reverse ++ (BB.drop (r + 1)).reverse)
  have hl : (LF.reverse ++ (BB.drop (r + 1)).reverse).length =
      c.fields.length + recNB d - (r + 1) := by simp [hBl, hLl]; omega
  rwa [hl] at this

/-- A prefix of the constructor's telescope ending in a field lifts into the iota rule's
binders. -/
theorem iotaCtx_lift_field {k : Nat} (hk : k < c.fields.length) :
    Ctx.Lift' (Lift.skipN (Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length))
        (k + 1)) (c.fields.length - (k + 1)))
      (((c.fields.map (·.type.instL (d.recLevels.map (·.inst ls)))).take (k + 1)).reverse ++
        (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse)
      ((iotaCtx d c).map (·.instL ls)).reverse := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hP : ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).take d.params.length =
      d.params.map (·.instL (d.recLevels.map (·.inst ls))) := by
    rw [← List.map_take, recBinders_take_params, List.map_map]
    simp [Function.comp_def, instL_instL]
  generalize hBB : (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) = BB at hP
  generalize hPP : d.params.map (·.instL (d.recLevels.map (·.inst ls))) = PP at hP
  generalize hFF : c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))) = FF
  have hBl : BB.length = recNB d := by rw [← hBB]; simp [hB]
  have hFl : FF.length = c.fields.length := by rw [← hFF]; simp
  have hLF : liftTele (d.allTypes.length + d.allCtors.length) FF =
      liftTele' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) FF := by
    rw [liftTele_eq_liftTele']; rfl
  have e : ((iotaCtx d c).map (·.instL ls)).reverse =
      ((liftTele' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) FF).drop
        (k + 1)).reverse ++
      ((liftTele' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) (FF.take (k + 1))).reverse ++
        ((BB.drop d.params.length).reverse ++ PP.reverse)) := by
    rw [iotaCtx_instL, hBB, hFF, hLF, ← liftTele'_take, ← hP]
    generalize liftTele' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) FF = L
    calc (BB ++ L).reverse = L.reverse ++ BB.reverse := List.reverse_append ..
      _ = (L.take (k + 1) ++ L.drop (k + 1)).reverse ++
          (BB.take d.params.length ++ BB.drop d.params.length).reverse := by
        rw [List.take_append_drop, List.take_append_drop]
      _ = _ := by simp only [List.reverse_append, List.append_assoc]
  rw [e]
  have h0 := Ctx.Lift'.skipN_append (Ctx.Lift'.refl (Γ := PP.reverse)) (BB.drop d.params.length).reverse
  have hlen0 : (BB.drop d.params.length).reverse.length = d.allTypes.length + d.allCtors.length := by
    simp [hBl, recNB]; omega
  rw [hlen0] at h0
  have h1 := Ctx.Lift'.consN_tele (FF.take (k + 1)) h0
  have hFk : (FF.take (k + 1)).length = k + 1 := by simp; omega
  rw [hFk] at h1
  have h2 := Ctx.Lift'.skipN_append h1
    ((liftTele' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) FF).drop (k + 1)).reverse
  have hl2 : ((liftTele' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) FF).drop
      (k + 1)).reverse.length = c.fields.length - (k + 1) := by simp [hFl]
  rwa [hl2] at h2

end

theorem ctorArgTys_eq {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    ctorArgTys d c ls = d.params.map (·.instL ls) ++ c.fields.map (·.type.instL ls) := by
  simp [ctorArgTys, Function.comp_def]

theorem iotaCtorArgs_getElem? {d : VInductDecl} {c : VConstructor} {i : Nat} :
    (iotaCtorArgs d c)[i]? =
      if i < d.params.length then some (.bvar (d.params.length - 1 - i +
        (d.allTypes.length + d.allCtors.length + c.fields.length)))
      else if i < d.params.length + c.fields.length then
        some (.bvar (c.fields.length - 1 - (i - d.params.length)))
      else none := by
  unfold iotaCtorArgs
  split
  · rw [List.getElem?_append_left (by simpa), bvars_getElem? (by assumption)]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [length_bvars]
    split
    · rw [bvars_getElem? (by omega)]; simp
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem recBinders_take_params' {d : VInductDecl} {ls : List VLevel} :
    ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).take d.params.length =
      d.params.map (·.instL (d.recLevels.map (·.inst ls))) := by
  rw [← List.map_take, recBinders_take_params, List.map_map]
  simp [Function.comp_def, instL_instL]

section
variable {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {Δ : List VExpr} {σ : Subst}
  {ρ : Valuation} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ)
  (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
    TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
include hAdm hBty

/-- The constructor's arguments in the iota rule have their slots as typed inputs. -/
theorem iota_ctor_dom {g : VExpr → TShape} (hg : ∀ v, g (.bvar v) = ρ v) (hTs : ⊢ (ctorArgTys d c (d.recLevels.map (·.inst ls))).reverse)
    (r : Nat) (hr : r < (iotaCtorArgs d c).length) :
    ∃ a, Interp Δ (teleCtx (ctorArgTys d c (d.recLevels.map (·.inst ls))) r)
        (teleEntry (ctorArgTys d c (d.recLevels.map (·.inst ls))) r)
        (Subst.dflt.consList (((iotaCtorArgs d c).take r).map (·.subst σ)))
        (Valuation.ofList (((iotaCtorArgs d c).take r).map (g))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (ctorArgTys d c (d.recLevels.map (·.inst ls))) r).subst
        (Subst.dflt.consList (((iotaCtorArgs d c).take r).map (·.subst σ))))
        ((iotaCtorArgs d c)[r].subst σ) (g (iotaCtorArgs d c)[r]) := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hlenC : (iotaCtorArgs d c).length = d.params.length + c.fields.length := by
    simp [iotaCtorArgs]
  have hL : (iotaCtorArgs d c).length = (ctorArgTys d c (d.recLevels.map (·.inst ls))).length := by
    rw [hlenC]; simp
  have hrT : r < (ctorArgTys d c (d.recLevels.map (·.inst ls))).length := hL ▸ hr
  have hN : recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) := by
    simp [recNB]; omega
  by_cases hrn : r < d.params.length
  · have WΨ := iotaCtx_lift_prefix (d := d) (c := c) (ls := ls) (r := r) (by omega)
    have e : teleCtx (ctorArgTys d c (d.recLevels.map (·.inst ls))) (r + 1) =
        (((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).take (r + 1)).reverse := by
      unfold teleCtx
      rw [ctorArgTys_eq, List.take_append_of_le_length (by simp; omega),
        ← recBinders_take_params', List.take_take, Nat.min_eq_left (by omega)]
    rw [← e] at WΨ
    refine dom_of_lift hAdm hTs hL hrT WΨ (fun i hi => ?_) hBty hg
    rw [iotaCtorArgs_getElem?, ite_eq_left (by omega), Lift.liftVar_skipN]
    simp only [Lift.liftVar, Option.some.injEq, VExpr.bvar.injEq]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, r = d.params.length + k := ⟨r - d.params.length, by omega⟩
    have hk : k < c.fields.length := by omega
    have WΨ := iotaCtx_lift_field (d := d) (c := c) (ls := ls) hk
    have e : teleCtx (ctorArgTys d c (d.recLevels.map (·.inst ls))) (d.params.length + k + 1) =
        ((c.fields.map (·.type.instL (d.recLevels.map (·.inst ls)))).take (k + 1)).reverse ++
          (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse := by
      unfold teleCtx
      rw [ctorArgTys_eq, List.take_append, List.take_of_length_le (by simp; omega),
        List.reverse_append]
      simp only [List.length_map]
      rw [show d.params.length + k + 1 - d.params.length = k + 1 by omega]
    rw [← e] at WΨ
    refine dom_of_lift hAdm hTs hL hrT WΨ (fun i hi => ?_) hBty hg
    rw [iotaCtorArgs_getElem?, Lift.liftVar_skipN, Lift.liftVar_consN]
    by_cases hik : i < k + 1
    · rw [ite_eq_right (show ¬ (d.params.length + k - i < d.params.length) by omega),
        ite_eq_left (show d.params.length + k - i < d.params.length + c.fields.length by omega),
        ite_eq_left hik]
      simp only [Option.some.injEq, VExpr.bvar.injEq]; omega
    · rw [ite_eq_left (show d.params.length + k - i < d.params.length by omega), ite_eq_right hik]
      simp only [Lift.liftVar_skipN, Lift.liftVar, Option.some.injEq, VExpr.bvar.injEq]; omega

end

theorem consList_bvars_map' {σ : Subst} {N K x : Nat} (hx : x < N) :
    Subst.dflt.consList ((bvars N K).map (·.subst σ)) x = σ (x + K) := by
  rw [Subst.consList_lt _ _ _ (by simpa [bvars] using hx)]
  simp [bvars, List.getElem_map, List.getElem_range, ← List.map_reverse]

/-! ## Lookups below a sort -/

theorem TShape.le_sort_cases {Δ : List VExpr} {b : TShape} {r : Univ}
    (h : b.LE Δ (.sort r)) : b.2 = .bot ∨ b.2 = .sort r := by
  have h2 := TShape.LE.def_mp (k := b.1) (Nat.le_refl _) (Nat.zero_le _) h
  rw [Shape.lift_self] at h2
  exact Shape.le_sort (show b.2.LE Δ (.sort r) from Shape.lift_sort ▸ h2)

theorem TEvaluates.le_of {Δ : List VExpr} (hΔ : ⊢ Δ) {n} {f : ShapeFun n} {A a : VExpr}
    {x s : TShape} (hf : ∀ e ∈ f, e.out.T.LE Δ s) {c : TShape} (h : TEvaluates Δ f A a x c) :
    c.LE Δ s := by
  induction h with
  | bot => exact TShape.bot_le' rfl
  | entry e he => exact hf e he
  | lower hle _ ih => exact hle.trans hΔ ih
  | join _ _ _ ih₁ ih₂ => exact TShape.join_le hΔ ih₁ ih₂

/-! ## Below the constructor shape at the slots -/

theorem TShape.ctor_le_ctor {Δ : List VExpr} (hΔ : ⊢ Δ) {j k : Nat} {cn : Name}
    {ls ls' : List VLevel} {ps fl ps' fl' : List VExpr} {fv : List (Shape j)}
    {fv' : List (Shape k)} (hl : CtorLabelEq Δ cn ls ps fl cn ls' ps' fl')
    (hf : List.Forall₂ (fun a b => TShape.LE Δ a.T b.T) fv fv')
    (hw : Shape.WF (n := j+1) Δ (.ctor cn ls ps fl fv)) :
    TShape.LE Δ (Shape.T (n := j+1) (.ctor cn ls ps fl fv))
      (Shape.T (n := k+1) (.ctor cn ls' ps' fl' fv')) := by
  refine (TShape.LE.def hΔ (k := max j k + 1) (Nat.succ_le_succ (Nat.le_max_left ..))
    (Nat.succ_le_succ (Nat.le_max_right ..))).2 ?_
  show Shape.LE Δ (.ctor cn ls ps fl (fv.map (Shape.lift (max j k))))
    (.ctor cn ls' ps' fl' (fv'.map (Shape.lift (max j k))))
  refine ⟨hl, Forall₂.map_iff.2 (Forall₂.imp hf fun a _ b _ h =>
    (TShape.LE.def hΔ (Nat.le_max_left ..) (Nat.le_max_right ..)).1 h), by simp [hw.2.1], ?_⟩
  rcases hw.2.2.2 with ⟨x, hx, hnb⟩ | h
  · exact .inl ⟨x.lift (max j k), List.mem_map_of_mem hx,
      fun hb => hnb ((Shape.lift_isBot (Nat.le_max_left ..)).1 hb)⟩
  · exact .inr h

/-- An approximant of a constructor application is below the constructor shape at the
arguments' labels and at upper bounds of the fields' approximants. -/
theorem ctorApp_le {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) {args : List VExpr}
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args) {g : VExpr → TShape}
    (hgb : ∀ a ∈ args, ∀ y, Interp Δ Γ a σ ρ y → y.LE Δ (g a)) {K : Nat}
    {fv : List (Shape K)}
    (hfv : List.Forall₂ (fun a x => (g a).LE Δ x.T) (args.drop d.params.length) fv)
    {y : TShape} (hy : Interp Δ Γ (.appN (.const cn ls) args) σ ρ y) :
    y.LE Δ (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ)) fv)) := by
  obtain ⟨c₁, ys, -, -, hysI, hc₁, hle₁⟩ := spine_invI (hc.curriedOut hls hlen _)
    (hc.curriedOut_compat hls hlen _) (hc.tele' hls) hΔ W (ctorConst_base hc hδ hi) _
    (Nat.le_of_eq hargs.1)
    (by rw [hargs.1, List.take_of_length_le (Nat.le_refl _)]; exact hargs) hy
  rw [hargs.1, List.drop_length] at hc₁
  rcases hc₁ with hb | ⟨-, k₀, ls₀, ps₀, fl₀, fv₀, rfl, hK₀, -, hfv₀⟩
  · exact TShape.bot_le' (TShape.le_bot hΔ hb hle₁)
  rcases TShape.le_ctor hΔ hle₁ with hb | ⟨j', ls', ps', fl', fv', rfl, hKlab, hfvle⟩
  · exact TShape.bot_le' hb
  have hlab := hKlab.trans hΔ hK₀
  rw [← List.map_take, ← List.map_drop] at hlab
  have h1 := Forall₂.comp hfvle hfv₀ fun _ _ _ a b => a.trans hΔ b
  have h2 : List.Forall₂ (fun a y => y.LE Δ (g a)) (args.drop d.params.length)
      (ys.drop d.params.length) :=
    Forall₂.imp (Forall₂.drop _ hysI) fun a ha y _ h => hgb a (List.mem_of_mem_drop ha) y h
  have h3 := Forall₂.trans_flip h1 h2 (T := fun x a => TShape.LE Δ x.T (g a))
    fun _ _ _ h h' => h.trans hΔ h'
  have h4 := Forall₂.comp h3 hfv fun _ _ _ a b => a.trans hΔ b
  exact TShape.ctor_le_ctor hΔ hlab h4 hy.wf

theorem forall₂_mem_left {α β : Type _} {R : α → β → Prop} {a : α} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → a ∈ l → ∃ b ∈ l', R a b
  | _, _, .cons h _t, .head _ => ⟨_, .head _, h⟩
  | _, _, .cons _ t, .tail _ ha => let ⟨b, hb, h⟩ := forall₂_mem_left t ha; ⟨b, .tail _ hb, h⟩

theorem forall₂_mem_right {α β : Type _} {R : α → β → Prop} {b : β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .cons h _t, .head _ => ⟨_, .head _, h⟩
  | _, _, .cons _ t, .tail _ hb => let ⟨a, ha, h⟩ := forall₂_mem_right t hb; ⟨a, .tail _ ha, h⟩

/-- **At a constructor with η and uninformative field inputs every approximant of its
application is `⊥`**: a constructor shape there would carry no information. -/
theorem ctorApp_le_bot_eta {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (heta : IsEtaCtor cn) {args : List VExpr}
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args) {g : VExpr → TShape}
    (hgb : ∀ a ∈ args.drop d.params.length, ∀ y, Interp Δ Γ a σ ρ y → y.LE Δ (g a))
    (hbot : ∀ a ∈ args.drop d.params.length, (g a).2 = .bot)
    {y : TShape} (hy : Interp Δ Γ (.appN (.const cn ls) args) σ ρ y) : y.2 = .bot := by
  obtain ⟨c₁, ys, hw₁, -, hysI, hc₁, hle₁⟩ := spine_invI (hc.curriedOut hls hlen _)
    (hc.curriedOut_compat hls hlen _) (hc.tele' hls) hΔ W (ctorConst_base hc hδ hi) _
    (Nat.le_of_eq hargs.1)
    (by rw [hargs.1, List.take_of_length_le (Nat.le_refl _)]; exact hargs) hy
  rw [hargs.1, List.drop_length] at hc₁
  rcases hc₁ with hb | ⟨-, k₀, ls₀, ps₀, fl₀, fv₀, rfl, -, -, hfv₀⟩
  · exact TShape.le_bot hΔ hb hle₁
  exfalso
  have h2 : List.Forall₂ (fun a y => y.LE Δ (g a)) (args.drop d.params.length)
      (ys.drop d.params.length) :=
    Forall₂.imp (Forall₂.drop _ hysI) fun a ha y _ h => hgb a ha y h
  have h3 : ∀ x ∈ fv₀, x.IsBot := by
    intro x hx
    obtain ⟨y', hy', hxy⟩ := forall₂_mem_left hfv₀ hx
    obtain ⟨a', ha', hya⟩ := forall₂_mem_right h2 hy'
    have hb := TShape.le_bot hΔ (hbot a' ha') (hxy.trans hΔ hya)
    have : x = .bot := hb
    rw [this]; exact Shape.isBot_bot
  rcases hw₁.2.2.2 with ⟨x, hx, hnb⟩ | hne
  · exact hnb (h3 x hx)
  · exact hne heta

/-! ## The iota rule at a stage -/

/-- The `q`th iota rule of a recursor the model reads, spelled through `iotaCtx`, `iotaArgs`,
`iotaBody` and `iotaTy`. -/
theorem RecSpec.iotaRule_eq {rn d j Tj} (hr : RecSpec rn d j Tj) {q : Nat} {c : VConstructor} :
    d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c =
      { uvars := d.recUVars
        lhs := .lams (iotaCtx d c) (.appN (.const rn (VLevel.params d.recUVars)) (iotaArgs d c))
        rhs := .lams (iotaCtx d c) (iotaBody d q c)
        type := .foralls (iotaCtx d c) (iotaTy d j c) } := by
  have hT : d.allTypes[j]? = some Tj := by
    exact VInductDecl.allTypes_getElem?_of_types hr.1.ind.type
  have hca : ∀ ls ps fs, d.ctorAppAt j c ls ps fs = .appN (.const c.name ls) (ps ++ fs) := by
    intro ls ps fs
    simp [VInductDecl.ctorAppAt, List.getOpt_eq_getElem?, hT, VInductiveType.ctorApp_of_none hr.1.nested]
  simp only [VInductDecl.iotaRule, hca, VInductDecl.recConst, hr.1.name, VLevel.params_length]
  rfl

theorem forall₂_liftOf_le {α : Type} {Δ : List VExpr} (hΔ : ⊢ Δ) {lv : Nat} {g : α → TShape} :
    ∀ {xs : List TShape} {L : List α}, List.Forall₂ (fun x a => LiftOf lv x (g a)) xs L →
      (∀ a ∈ L, (g a).WF Δ ∧ (g a).1 ≤ lv) → List.Forall₂ (TShape.LE Δ) (L.map g) xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hg =>
    .cons (h.le hΔ (hg _ (.head _)).1 (hg _ (.head _)).2)
      (forall₂_liftOf_le hΔ t fun a ha => hg a (.tail _ ha))

/-! ## Positions -/

theorem mem_bvars {n k : Nat} {a : VExpr} (h : a ∈ bvars n k) : ∃ i < n, a = .bvar (i + k) := by
  simp only [bvars, List.mem_map, List.mem_reverse, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h; exact ⟨i, hi, rfl⟩

theorem ofList_bvars_map {g : VExpr → TShape} {N K i : Nat} (hi : i < N) :
    Valuation.ofList ((bvars N K).map g) i = g (.bvar (i + K)) := by
  simp only [Valuation.ofList]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [bvars, List.getElem_map, List.getElem_range, ← List.map_reverse]

end Lean4Lean.Labelled
