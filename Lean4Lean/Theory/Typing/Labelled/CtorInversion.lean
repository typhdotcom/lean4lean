import Lean4Lean.Theory.Typing.Labelled.IndInversion

/-!
# Constructor no-confusion and injectivity

The type former's argument, for constructors. The probe is the constructor shape of one
application at `⊥` fields, reached by lookups through a one-path curried graph (`ctorProbe`);
soundness moves it to the other application; below a curried constructor graph every approximant
of a saturated application is below a constructor shape at its own arguments (`spine_invI`), so
the order reads back the constructor, its levels, and its parameters and fields along its
telescope. The probe exists when the constructor shape at `⊥` fields is well formed and
informative: the instance is not a proposition and the constructor is not a structure's with η.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- A one-path curried shape along the telescope `Rs` from the arguments `pre`, labelled by the
arguments `rest`, with `⊥` inputs, ending in the constructor shape at `⊥` fields. -/
def ctorProbe (cn : Name) (ls : List VLevel) (np : Nat) :
    List VExpr → List VExpr → List VExpr → TShape
  | R :: Rs, pre, a :: rest =>
    let c := ctorProbe cn ls np Rs (pre ++ [a]) rest
    Shape.T (n := c.1 + 1) (.lam (R.subst (Subst.dflt.consList pre)) [⟨a, .bot, c.2⟩])
  | _, pre, _ => Shape.T (n := 1)
    (.ctor cn ls (pre.take np) (pre.drop np) ((pre.drop np).map fun _ => (.bot : Shape 0)))

theorem ctorProbe_nil {cn : Name} {ls : List VLevel} {np : Nat} {pre rest : List VExpr} :
    ctorProbe cn ls np [] pre rest = Shape.T (n := 1)
      (.ctor cn ls (pre.take np) (pre.drop np) ((pre.drop np).map fun _ => (.bot : Shape 0))) := by
  cases rest <;> rfl

theorem ctorProbe_not_bot {cn : Name} {ls : List VLevel} {np : Nat} :
    ∀ (Rs pre rest : List VExpr), ¬ (ctorProbe cn ls np Rs pre rest).2.IsBot
  | [], _, _ => id
  | _ :: _, _, [] => id
  | _ :: Rs, pre, a :: rest => fun h =>
    ctorProbe_not_bot Rs (pre ++ [a]) rest (h _ (List.mem_singleton_self _))

/-- The probe's inputs are `⊥`. -/
theorem ctorProbe_follow_bot {cn : Name} {ls : List VLevel} {np : Nat} :
    ∀ (Rs pre rest : List VExpr) (path : List Nat) (es : List (Entry TShape)),
      (ctorProbe cn ls np Rs pre rest).follow path = some es → ∀ e ∈ es, e.inp.2 = .bot
  | _, _, _, [], es, h => by cases h; simp
  | [], pre, rest, i :: is, es, h => by
    rw [ctorProbe_nil] at h; simp [TShape.follow, TShape.entries, Shape.graph] at h
  | _ :: _, _, [], i :: is, es, h => by
    simp [ctorProbe, TShape.follow, TShape.entries, Shape.graph] at h
  | _ :: Rs, pre, a :: rest, i :: is, es, h => by
    cases i with
    | succ i => simp [ctorProbe, TShape.follow, TShape.entries, Shape.graph] at h
    | zero =>
      simp only [ctorProbe, TShape.follow, TShape.entries, Shape.graph, List.map_cons,
        List.map_nil, List.getElem?_cons_zero] at h
      obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.1 h
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact ctorProbe_follow_bot Rs (pre ++ [a]) rest is es' h' e he

/-- The probe's full path is labelled by the arguments, and ends in the constructor shape at
them. -/
theorem ctorProbe_follow_full {cn : Name} {ls : List VLevel} {np : Nat} :
    ∀ (Rs pre rest : List VExpr) (path : List Nat) (es : List (Entry TShape)),
      rest.length = Rs.length → (ctorProbe cn ls np Rs pre rest).follow path = some es →
      es.length = Rs.length →
      pre ++ es.map (·.tm) = pre ++ rest ∧
        (ctorProbe cn ls np Rs pre rest).leafOf es = ctorProbe cn ls np [] (pre ++ rest) []
  | [], pre, rest, path, es, hr, hf, hl => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    obtain rfl : es = [] := List.eq_nil_of_length_eq_zero hl
    simp [TShape.leafOf, ctorProbe_nil]
  | _ :: _, _, [], _, _, hr, _, _ => nomatch hr
  | R :: Rs, pre, a :: rest, [], es, hr, hf, hl => by cases hf; cases hl
  | R :: Rs, pre, a :: rest, i :: is, es, hr, hf, hl => by
    cases i with
    | succ i => simp [ctorProbe, TShape.follow, TShape.entries, Shape.graph] at hf
    | zero =>
      simp only [ctorProbe, TShape.follow, TShape.entries, Shape.graph, List.map_cons,
        List.map_nil, List.getElem?_cons_zero] at hf
      obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.1 hf
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hr hl
      obtain ⟨h1, h2⟩ := ctorProbe_follow_full Rs (pre ++ [a]) rest is es' hr h' hl
      refine ⟨by simpa using h1, ?_⟩
      rw [TShape.leafOf_cons]
      simp only [List.append_assoc, List.singleton_append] at h2
      exact h2

section
variable {cn : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {c : VConstructor}
  {ls : List VLevel} (hc : CtorSpec cn d t T c) (hls : ∀ l ∈ ls, l.WF LModel.U)
  (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = true)
  (heta : ¬IsEtaCtor cn)
include hc hls hlen hrel heta

theorem ctorProbe_spec :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = ctorArgTys d c ls → rest.length = Rs.length →
      pre.length = Q.length → ∀ {Δ} {xs : List TShape}, ⊢ Δ → xs.length = pre.length →
      ArgsEq Δ (ctorArgTys d c ls) (pre ++ rest) (pre ++ rest) →
      (ctorProbe cn ls d.params.length Rs pre rest).WF Δ ∧
      CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ pre
        xs Rs (ctorProbe cn ls d.params.length Rs pre rest)
  | [], Q, pre, rest, hQ, hr, hp, Δ, xs, hΔ, hxs, hargs => by
    simp only [List.append_nil] at hQ; subst hQ
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    simp only [List.append_nil] at hargs
    have hl := hc.argsEq hls hlen hargs
    rw [ctorProbe_nil]
    refine ⟨⟨hl.refl_l, by simp, fun x hx => ?_, .inr heta⟩,
      .inr ⟨hrel, 0, ls, _, _, _, rfl, hl.refl_l, fun x hx => ?_, ?_⟩⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; trivial
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; trivial
    · have key : ∀ (L : List VExpr) (ys : List TShape), L.length = ys.length →
          List.Forall₂ (fun (x : Shape 0) y => TShape.LE Δ x.T y)
            (L.map fun _ => (.bot : Shape 0)) ys := by
        intro L
        induction L with
        | nil =>
          intro ys h
          cases ys with
          | nil => exact .nil
          | cons y ys => exact absurd h.symm (Nat.succ_ne_zero _)
        | cons a L ih =>
          intro ys h
          cases ys with
          | nil => exact absurd h (Nat.succ_ne_zero _)
          | cons y ys => exact .cons (TShape.bot_le' rfl) (ih ys (Nat.succ.inj h))
      exact key _ _ (by simp [hxs])
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, Δ, xs, hΔ, hxs, hargs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    obtain ⟨u, hR⟩ := tele_entry (hQ ▸ (show ⊢ (ctorArgTys d c ls).reverse from hc.tele' hls))
    have hQ' : (Q ++ [R]) ++ Rs = ctorArgTys d c ls := by simp [← hQ]
    have hargs' : ArgsEq Δ (ctorArgTys d c ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hargs
    obtain ⟨hw, hcI⟩ := ctorProbe_spec Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hΔ
      (xs := xs ++ [Shape.T (n := (ctorProbe cn ls d.params.length Rs (pre ++ [a]) rest).1) .bot])
      (by simp [hxs]) hargs'
    have hpa : ArgsEq Δ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hargs').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    have hRp := hR.Lsubst hΔ (hpa.take hp hp).2.2
    refine ⟨⟨by simp, fun e he => ?_, ⟨fun e he => ?_, fun e he e' he' Θ τ hΘ W _ _ => ?_⟩,
      .refl hRp⟩, .inr ⟨_, _, _, rfl, .refl hRp, fun e he => ?_⟩⟩
    · cases List.mem_singleton.1 he; exact ctorProbe_not_bot Rs (pre ++ [a]) rest
    · cases List.mem_singleton.1 he; exact ⟨.refl hRp, ha, Shape.WF.bot_mem, hw⟩
    · cases List.mem_singleton.1 he; cases List.mem_singleton.1 he'
      exact (hw.subst hΘ W).coherent
    · cases List.mem_singleton.1 he; exact hcI
  | _ :: _, _, _, [], _, hr, _, _, _, _, _, _ => nomatch hr

/-- The probe is an approximant of the constant. -/
theorem ctorProbe_const {Δ Γ : List VExpr} (hΔ : ⊢ Δ) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) {args : List VExpr}
    (hargs : ArgsEq Δ (ctorArgTys d c ls) args args) {σ ρ} :
    Interp Δ Γ (.const cn ls) σ ρ (ctorProbe cn ls d.params.length (ctorArgTys d c ls) [] args) := by
  obtain ⟨hw, hcI⟩ := ctorProbe_spec hc hls hlen hrel heta _ [] [] args rfl
    hargs.1 rfl hΔ (xs := []) rfl hargs
  have hargl : args.length = (ctorArgTys d c ls).length := hargs.1
  obtain ⟨D, hDI, hDT, hDS⟩ : ∃ D, (∀ xs : List TShape, Interp Δ (ctorArgTys d c ls).reverse
      (.appN (.const T.name ls) (ctorResArgs d c ls)) (Subst.dflt.consList args)
      (Valuation.ofList xs) D) ∧ D.HasType Δ .type ∧
      D.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
        (Subst.dflt.consList args)) (.appN (.const cn ls) args)
        (ctorProbe cn ls d.params.length [] args []) := by
    have hw0 := (ctorProbe_spec hc hls hlen hrel heta [] (ctorArgTys d c ls) args [] (by simp)
      rfl (by simp [hargl]) hΔ (xs := args.map fun _ => TShape.bot) (by simp)
      (by simpa using hargs)).1
    rw [ctorProbe_nil] at hw0 ⊢
    exact ctorLeaf_bot hc hls hlen hΔ hargs hrel (fun _ y hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl) hw0
  refine .ctorConst (dom := fun _ => TShape.bot) (dcod := fun _ => D) hc hδ hi hls hlen hcI hw
    (fun _ _ _ _ => .bot (n := 0))
    (fun path pre e hf => by
      have hb := ctorProbe_follow_bot _ [] args path _ hf e (List.mem_append_right _ (.head _))
      have hty : e.inp.HasType Δ TShape.bot := by
        revert hb; obtain ⟨k, s⟩ := e.inp; intro hb
        have : s = .bot := hb; subst this; exact .bot (.bot (.sort rfl))
      exact ⟨.bot (.sort rfl), .bot_subject hb hty, TShape.WF.bot (n := 0)⟩)
    (fun path es hf hl => by
      obtain ⟨h1, -⟩ := ctorProbe_follow_full _ [] args path es hargl hf hl
      simp only [List.nil_append] at h1
      rw [pathStage, h1]; exact hDI _)
    (fun path es hf hl => by
      obtain ⟨h1, h2⟩ := ctorProbe_follow_full _ [] args path es hargl hf hl
      simp only [List.nil_append] at h1 h2
      simp only [pathStage, h1]
      exact ⟨hDT, h2 ▸ hDS⟩)
    (.refl hw)

/-- The probe approximates the application it was built from, at the identity stage. -/
theorem ctorProbe_interp {Γ : List VExpr} (hΓ : ⊢ Γ) {ρ} :
    ∀ (Rs Q pre rest : List VExpr), Q ++ Rs = ctorArgTys d c ls → rest.length = Rs.length →
      pre.length = Q.length → ArgsEq Γ (ctorArgTys d c ls) (pre ++ rest) (pre ++ rest) →
      Interp Γ Γ (.appN (.const cn ls) pre) .id ρ (ctorProbe cn ls d.params.length Rs pre rest) →
      Interp Γ Γ (.appN (.const cn ls) (pre ++ rest)) .id ρ
        (ctorProbe cn ls d.params.length [] (pre ++ rest) [])
  | [], _, pre, rest, _, hr, _, _, h => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hr
    rw [ctorProbe_nil] at h; simpa [ctorProbe_nil] using h
  | R :: Rs, Q, pre, a :: rest, hQ, hr, hp, hall, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    have hQ' : (Q ++ [R]) ++ Rs = ctorArgTys d c ls := by simp [← hQ]
    have hall' : ArgsEq Γ (ctorArgTys d c ls) ((pre ++ [a]) ++ rest) ((pre ++ [a]) ++ rest) := by
      simpa using hall
    have hpa : ArgsEq Γ (Q ++ [R]) (pre ++ [a]) (pre ++ [a]) :=
      (hQ' ▸ hall').take (by simp [hp]) (by simp [hp])
    have ha := hpa.last
    obtain ⟨_, hAty⟩ := ha.LisType hΓ
    have hstep : Interp Γ Γ (.appN (.const cn ls) (pre ++ [a])) .id ρ
        (ctorProbe cn ls d.params.length Rs (pre ++ [a]) rest) := by
      rw [appN_append_singleton]
      obtain ⟨hw, -⟩ := ctorProbe_spec hc hls hlen hrel heta Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr
          (by simp [hp]) hΓ (xs := (pre ++ [a]).map fun _ => TShape.bot) (by simp) hall'
      refine .app (x := Shape.T (n := (ctorProbe cn ls d.params.length Rs (pre ++ [a]) rest).1)
        .bot) h .bot ?_ (.refl hw) ?_
      · refine .entry _ (List.mem_singleton_self _) ?_ (.refl TShape.WF.bot)
        rw [subst_id]; exact .refl hAty ha
      · exact .of_typed ha (by rw [subst_id]; exact .refl hAty)
    have := ctorProbe_interp hΓ Rs (Q ++ [R]) (pre ++ [a]) rest hQ' hr (by simp [hp]) hall' hstep
    simpa using this
  | _ :: _, _, _, [], _, hr, _, _, _ => nomatch hr

/-- The probe: a constructor's application at arguments typed along its telescope has its
constructor shape at `⊥` fields among its approximants, at the identity stage. -/
theorem ctorAtom_interp {Γ : List VExpr} (hΓ : ⊢ Γ) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) {args : List VExpr}
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args) {ρ} :
    Interp Γ Γ (.appN (.const cn ls) args) .id ρ
      (Shape.T (n := 1) (.ctor cn ls (args.take d.params.length) (args.drop d.params.length)
        ((args.drop d.params.length).map fun _ => (.bot : Shape 0)))) := by
  have := ctorProbe_interp hc hls hlen hrel heta hΓ (ρ := ρ) _ [] [] args rfl hargs.1 rfl hargs
    (ctorProbe_const hc hls hlen hrel heta hΓ hδ hi hargs)
  rwa [ctorProbe_nil, List.nil_append] at this

end

/-- **Constructor no-confusion and injectivity, from soundness**: two applications with the same
approximants, the first of an informative constructor (its instance not a proposition, not a
structure's with η), are of the same constructor at equivalent levels, with parameters and fields
related along its telescope. -/
theorem ctorLabel_of_soundEq [LabelledSound] {Γ : List VExpr} (hΓ : ⊢ Γ)
    {cn cn' : Name} {d d' : VInductDecl} {t t' : Nat} {T T' : VInductiveType}
    {c c' : VConstructor} {ls ls' : List VLevel}
    (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (hrel : (Univ.mk (d.level.inst ls)).rel = true) (heta : ¬IsEtaCtor cn)
    (hc' : CtorSpec cn' d' t' T' c') (hδ' : LModel.δ cn' = none)
    (hi' : LModel.env.inducts cn' = none)
    (hls' : ∀ l ∈ ls', l.WF LModel.U) (hlen' : ls'.length = d'.uvars)
    {args args' : List VExpr} (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    (hargs' : ArgsEq Γ (ctorArgTys d' c' ls') args' args')
    (H : SoundEq Γ (.appN (.const cn ls) args) (.appN (.const cn' ls') args')) :
    CtorLabelEq Γ cn ls (args.take d.params.length) (args.drop d.params.length)
      cn' ls' (args'.take d'.params.length) (args'.drop d'.params.length) := by
  have hprobe := ctorAtom_interp hc hls hlen hrel heta hΓ hδ hi hargs (ρ := .nil)
  have hmove := (H (Adm.bot hΓ (.id hΓ))).1 hprobe
  obtain ⟨c₁, ys, -, -, -, hc₁, hle₁⟩ := spine_invI (hc'.curriedOut hls' hlen' _)
    (hc'.curriedOut_compat hls' hlen' _) (hc'.tele' hls') hΓ (.id hΓ) (ctorConst_base hc' hδ' hi')
    _ (Nat.le_of_eq hargs'.1)
    (by rw [hargs'.1, List.take_of_length_le (Nat.le_refl _)]; exact hargs') hmove
  rw [hargs'.1, List.drop_length] at hc₁
  rcases hc₁ with hb | ⟨-, k₁, ls₁, ps₁, fl₁, fv₁, rfl, hK₁, -, -⟩
  · cases TShape.le_bot hΓ hb hle₁
  rcases TShape.le_ctor hΓ hle₁ with hb | ⟨j, ls₂, ps₂, fl₂, fv₂, he, hl, -⟩
  · cases hb
  have e := congrArg TShape.ctorLabels he
  simp only [TShape.ctorLabels, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have := hl.trans hΓ hK₁
  simpa using this

/-- The same, at a definitional equality. -/
theorem ctorLabel_of_defeq [LabelledSound] {Γ : List VExpr} (hΓ : ⊢ Γ)
    {cn cn' : Name} {d d' : VInductDecl} {t t' : Nat} {T T' : VInductiveType}
    {c c' : VConstructor} {ls ls' : List VLevel}
    (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (hrel : (Univ.mk (d.level.inst ls)).rel = true) (heta : ¬IsEtaCtor cn)
    (hc' : CtorSpec cn' d' t' T' c') (hδ' : LModel.δ cn' = none)
    (hi' : LModel.env.inducts cn' = none)
    (hls' : ∀ l ∈ ls', l.WF LModel.U) (hlen' : ls'.length = d'.uvars)
    {args args' : List VExpr} (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    (hargs' : ArgsEq Γ (ctorArgTys d' c' ls') args' args') {S : VExpr}
    (H : Γ ⊢ .appN (.const cn ls) args ≡ .appN (.const cn' ls') args' : S) :
    CtorLabelEq Γ cn ls (args.take d.params.length) (args.drop d.params.length)
      cn' ls' (args'.take d'.params.length) (args'.drop d'.params.length) :=
  ctorLabel_of_soundEq hΓ hc hδ hi hls hlen hrel heta hc' hδ' hi' hls' hlen' hargs hargs'
    (H.sound hΓ).eq

end Lean4Lean.Labelled
