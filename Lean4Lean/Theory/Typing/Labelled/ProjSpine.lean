import Lean4Lean.Theory.Typing.Labelled.TeleDom
import Lean4Lean.Theory.Typing.Labelled.Soundness

/-!
# Constructor spines along a derivation

What the soundness induction carries for a constructor's application, so that `projIota` and
`projEta` can rebuild its constructor shape (`CtorSF`): its arguments are typed along the
constructor's telescope, each is semantically typed at its instantiated entry with codes that
are types (`SoundTyT`), and the type the application is derived at has only approximants of the
rest of the telescope (`TyIncl`). A Π-type's inclusion in another gives the domains' and, at an
argument, the codomains' (`TyIncl.forallE_dom`, `TyIncl.forallE_cod`), which is the `appDF` step.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- Every approximant of `A` is one of `B`. -/
def TyIncl (Γ : List VExpr) (A B : VExpr) : Prop :=
  ∀ ⦃Δ σ ρ⦄, Adm Δ Γ σ ρ → ∀ {m}, Interp Δ Γ A σ ρ m → Interp Δ Γ B σ ρ m

theorem TyIncl.refl {Γ : List VExpr} {A : VExpr} : TyIncl Γ A A := fun _ _ _ _ _ h => h

theorem TyIncl.trans {Γ : List VExpr} {A B C : VExpr} (h1 : TyIncl Γ A B) (h2 : TyIncl Γ B C) :
    TyIncl Γ A C := fun _ _ _ hAdm _ h => h2 hAdm (h1 hAdm h)

theorem SoundEq.tyIncl {Γ : List VExpr} {A B : VExpr} (h : SoundEq Γ A B) : TyIncl Γ A B :=
  fun _ _ _ hAdm _ hm => (h hAdm).1 hm

theorem SoundTyT.incl {Γ : List VExpr} {t A B : VExpr} (h : SoundTyT Γ t A) (hI : TyIncl Γ A B)
    (hE : TyEq Γ A B) : SoundTyT Γ t B := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨m', a, h1, h2, h3, h4, h5⟩ := h hAdm hm
  exact ⟨m', a, h1, h2, hI hAdm h3, h4, h5.conv (TyEq.symm (hE.subst hAdm.ctx hAdm.stage))⟩

/-! ## Π-types included in Π-types -/

theorem TyIncl.forallE_label {Γ : List VExpr} {A₀ B₀ A₁ B₁ : VExpr} {u v : VLevel}
    (hΓ : ⊢ Γ) (hA₀ : Γ ⊢ A₀ : .sort u) (hB₀ : A₀ :: Γ ⊢ B₀ : .sort v)
    (H : TyIncl Γ (.forallE A₀ B₀) (.forallE A₁ B₁)) : PiLabelEq Γ A₀ B₀ A₁ B₁ := by
  have hprobe : Interp Γ Γ (.forallE A₀ B₀) .id .nil
      (Shape.T (n := 1) (.piAtom (A₀.subst .id) (B₀.subst Subst.id.lift))) := by
    refine Interp.piAtom (u := u) (v := v) ?_ ?_ hA₀ hB₀
    · simpa using hA₀
    · simpa using hB₀
  have hmove := H (.bot hΓ (.id hΓ)) hprobe
  simp only [subst_id, VExpr.id_lift] at hmove
  have hlab := hmove.le_piAtom
  simp only [subst_id, VExpr.id_lift] at hlab
  exact hlab

theorem Interp.forallE_ty {Δ Γ : List VExpr} {A B : VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {u v : VLevel} (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) :
    Δ ⊢ A.subst σ : .sort u ∧ A.subst σ :: Δ ⊢ B.subst σ.lift : .sort v := by
  have hAσ := hA.Lsubst hAdm.ctx hAdm.stage
  exact ⟨hAσ, hB.Lsubst (show ⊢ (A.subst σ :: Δ) from ⟨hAdm.ctx, _, hAσ⟩) (hAdm.stage.lift hA)⟩

/-- **The domains**: an approximant of `A` is the domain of a Π-shape with no entries. -/
theorem TyIncl.forallE_dom {Γ : List VExpr} {A B E R : VExpr} {u v : VLevel}
    (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v)
    (hTA : TypedAt Γ A .type) (hCA : CodeAt Γ A)
    (H : TyIncl Γ (.forallE A B) (.forallE E R)) : TyIncl Γ A E := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  obtain ⟨n, s⟩ := m
  obtain ⟨hAσ, hBσ⟩ := Interp.forallE_ty hAdm hA hB
  have hw : Shape.WF (n := n+1) Δ (.forallE (A.subst σ) (B.subst σ.lift) s []) :=
    ⟨⟨u, hAσ⟩, ⟨v, hBσ⟩, hCA hAdm hm, ⟨nofun, nofun⟩, trivial⟩
  have hP : Interp Δ Γ (.forallE A B) σ ρ
      (Shape.T (n := n+1) (.forallE (A.subst σ) (B.subst σ.lift) s [])) :=
    .forallE hm (hTA.apply hAdm hm) hw nofun nofun (TShape.LE.T.2 (.refl hw)) ⟨u, hA⟩ ⟨v, hB⟩
  cases H hAdm hP with
  | forallE hE _ hwf _ _ hle =>
    obtain ⟨-, hd, -⟩ := hle.forallE_decomp hΔ hwf (.refl hwf.2.2.2.1)
    exact hE.mono hΔ hd

/-- **The codomains, at an argument**: an approximant of `B[a]` is the output of a Π-shape with one
entry, at `a`'s label and a slot above an approximant of `a`, whose lookup in the other Π-type's
graph is an approximant of `R` there. -/
theorem TyIncl.forallE_cod {Γ : List VExpr} (hΓ : ⊢ Γ) {A B E R a : VExpr} {u v : VLevel}
    (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) (hPB : B.Pinned (A :: Γ))
    (ha : Γ ⊢ a : A) (hTA : TypedAt Γ A .type) (hsa : SoundTy Γ a A)
    (hCB : CodeAt Γ (B.inst a)) (hAE : TyEq Γ A E)
    (H : TyIncl Γ (.forallE A B) (.forallE E R)) : TyIncl Γ (B.inst a) (R.inst a) := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  obtain ⟨x, hBx, hax⟩ := (Interp.inst hΔ hΓ hA ha hB hPB W hAdm hsa hwρ).1 hm
  obtain ⟨x', D, hax', hxx', hD, hsl⟩ := hsa hAdm hax
  rw [Subst.one_comp] at hBx
  have hBx' := hBx.mono_val hΔ (Valuation.LE.push.2 ⟨Valuation.LE.refl hwρ, hxx'⟩)
  have hwm : m.WF Δ := hm.wf
  have hwx : x'.WF Δ := hax'.wf
  have hwD : D.WF Δ := hD.wf
  obtain ⟨hAσ, hBσ⟩ := Interp.forallE_ty hAdm hA hB
  have haσ : Δ ⊢ a.subst σ : A.subst σ := ha.Lsubst hΔ W
  -- the probe, at a level holding all three
  generalize hN : max D.1 (max x'.1 m.1) = N
  have hDN : D.1 ≤ N := by omega
  have hxN : x'.1 ≤ N := by omega
  have hmN : m.1 ≤ N := by omega
  have hmw : Shape.WF Δ (m.2.lift N) (some ((B.subst σ.lift).inst (a.subst σ))) := by
    have := hCB hAdm hm
    rw [subst_inst] at this
    exact (Shape.lift_wf hmN).2 this
  have hw : Shape.WF (n := N+1) Δ (.forallE (A.subst σ) (B.subst σ.lift) (D.2.lift N)
      [⟨a.subst σ, x'.2.lift N, m.2.lift N⟩]) := by
    refine ⟨⟨u, hAσ⟩, ⟨v, hBσ⟩, (Shape.lift_wf hDN).2 hsl.2, ⟨fun e he => ?_, ?_⟩, trivial⟩
    · cases List.mem_singleton.1 he
      exact ⟨.refl hAσ, haσ, (Shape.lift_wf hxN).2 hwx, hmw⟩
    · intro e he e' he' Θ τ hΘ W' _ _
      cases List.mem_singleton.1 he; cases List.mem_singleton.1 he'
      exact (hmw.forget.subst hΘ W').coherent
  have hDT : (Shape.T (D.2.lift N)).HasType Δ .type :=
    (hTA.apply hAdm hD).lift_subject hΔ hDN
  have hP : Interp Δ Γ (.forallE A B) σ ρ (Shape.T (n := N+1) (.forallE (A.subst σ)
      (B.subst σ.lift) (D.2.lift N) [⟨a.subst σ, x'.2.lift N, m.2.lift N⟩])) := by
    refine .forallE (hD.mono hΔ (TShape.lift_le_self hΔ hDN hwD)) hDT hw (fun e he => ?_)
      (fun e he => ?_) (TShape.LE.T.2 (.refl hw)) ⟨u, hA⟩ ⟨v, hB⟩
    · cases List.mem_singleton.1 he
      exact (hsl.1.lift_subject hΔ hxN).mono_r hΔ (TShape.self_le_lift hΔ hDN hwD) hDT
    · cases List.mem_singleton.1 he
      exact (hBx'.mono_val hΔ (Valuation.LE.push.2 ⟨Valuation.LE.refl hwρ,
        TShape.self_le_lift hΔ hxN hwx⟩)).mono hΔ (TShape.lift_le_self hΔ hmN hwm)
  -- moved to the other Π-type, whose graph covers the entry
  cases H hAdm hP with
  | forallE _ _ hwf _ hbody hle hEt hRt =>
  obtain ⟨hlab, -, hcov⟩ := hle.forallE_decomp hΔ hwf (.refl hwf.2.2.2.1)
  obtain ⟨_, hEty⟩ := hEt
  obtain ⟨_, hRty⟩ := hRt
  have hR := sound_graph_lookup (show ⊢ (E :: Γ) from ⟨hΓ, _, hEty⟩) hEty hRty hΔ W hbody
    (x := Shape.T (x'.2.lift N)) ((Shape.lift_wf hxN).2 hwx) hwρ haσ hlab.1 (hcov _ (List.mem_singleton_self _))
  have hR' : Interp Δ (E :: Γ) R ((Subst.one a).comp σ) (ρ.push (Shape.T (x'.2.lift N))) m := by
    rw [Subst.one_comp]; exact hR.mono hΔ (TShape.self_le_lift hΔ hmN hwm)
  have haE : Γ ⊢ a : E := hAE.defeqDF ha
  have Wθ : SubstEq Γ (.one a) (.one a) (E :: Γ) := by
    refine .cons ?_ hEty ?_
    · simpa [Subst.one] using SubstEq.id hΓ
    · simpa [Subst.one, subst_id] using haE
  rw [inst_eq]
  refine hR'.of_substTerm hΔ hΓ Wθ rfl (fun {_ _} hlk => ?_)
  cases hlk with
  | zero => exact hax'.mono hΔ (TShape.lift_le_self hΔ hxN hwx)
  | succ hlk => exact .bvar hlk (.refl (hwρ hlk))

/-! ## The invariant -/

/-- The rest of a constructor's telescope after the arguments `args`, at them. -/
abbrev ctorRest (d : VInductDecl) (T : VInductiveType) (c : VConstructor) (ls : List VLevel)
    (args : List VExpr) : VExpr :=
  (VExpr.foralls ((ctorArgTys d c ls).drop args.length)
    (.appN (.const T.name ls) (ctorResArgs d c ls))).subst (Subst.dflt.consList args)

/-- **A constructor's spine**, read off a derivation of `t : A`: when `t` is a constructor applied
to arguments, they are typed along its telescope, each is semantically typed at its entry, and `A`
has only approximants of the rest of the telescope. -/
def CtorSF (Γ : List VExpr) (t A : VExpr) : Prop :=
  ∀ {cn ls args d t₀ T c}, t = .appN (.const cn ls) args → CtorSpec cn d t₀ T c →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars → args.length ≤ (ctorArgTys d c ls).length →
    ArgsEq Γ ((ctorArgTys d c ls).take args.length) args args ∧
    (∀ r < args.length, SoundTyT Γ (args.getD r default)
      ((teleEntry (ctorArgTys d c ls) r).subst (Subst.dflt.consList (args.take r)))) ∧
    TyIncl Γ A (ctorRest d T c ls args)

theorem appN_const_ne {cn : Name} {ls : List VLevel} {t : VExpr} (ht : ∀ f a, t ≠ .app f a)
    (hc : ∀ c ls, t ≠ .const c ls) (args : List VExpr) : VExpr.appN (.const cn ls) args ≠ t :=
  appN_ne_of_ne (P := (· ≠ t)) (fun f a h => ht f a h.symm) args (fun h => hc _ _ h.symm)

theorem appN_const_eq_const {cn c : Name} {ls ls' : List VLevel} :
    ∀ {args : List VExpr}, VExpr.const c ls' = .appN (.const cn ls) args →
      args = [] ∧ c = cn ∧ ls' = ls
  | [], h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | a :: args, h => by
    rw [← List.dropLast_concat_getLast (List.cons_ne_nil a args), appN_append_singleton] at h
    cases h

theorem app_eq_appN_const {cn : Name} {ls : List VLevel} {f a : VExpr} :
    ∀ {L : List VExpr}, VExpr.app f a = .appN (.const cn ls) L →
      ∃ args, L = args ++ [a] ∧ f = .appN (.const cn ls) args
  | [], h => by cases h
  | b :: L, h => by
    have e := List.dropLast_concat_getLast (List.cons_ne_nil b L)
    rw [← e, appN_append_singleton] at h
    cases h
    exact ⟨_, e.symm, rfl⟩

/-- A term that is not a constant's application has nothing to carry. -/
theorem CtorSF.of_head {Γ : List VExpr} {t A : VExpr} (ht : ∀ f a, t ≠ .app f a)
    (hc : ∀ c ls, t ≠ .const c ls) : CtorSF Γ t A :=
  fun he => absurd he.symm (appN_const_ne ht hc _)

/-- Nor is an application of a term that is not one. -/
theorem CtorSF.app_of_head {Γ : List VExpr} {F a A : VExpr} (hf : ∀ f a, F ≠ .app f a)
    (hc : ∀ c ls, F ≠ .const c ls) : CtorSF Γ (.app F a) A := fun he =>
  let ⟨args, _, h⟩ := app_eq_appN_const he
  absurd h.symm (appN_const_ne hf hc args)

theorem CtorSF.conv {Γ : List VExpr} {t A B : VExpr} (h : CtorSF Γ t A) (hAB : SoundEq Γ A B) :
    CtorSF Γ t B := fun he hc hls hlen hl =>
  let ⟨h1, h2, h3⟩ := h he hc hls hlen hl
  ⟨h1, h2, hAB.symm.tyIncl.trans h3⟩

/-- **A constructor, unapplied**: its type has only approximants of its telescope. -/
theorem CtorSF.const {Γ : List VExpr} {cn : Name} {ls : List VLevel} {A : VExpr}
    (h : ∀ {d t T c}, CtorSpec cn d t T c → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
      TyIncl Γ A (ctorPi d T c ls)) :
    CtorSF Γ (.const cn ls) A := by
  intro cn' ls' args d t₀ T c he hc hls hlen _
  obtain ⟨rfl, rfl, rfl⟩ := appN_const_eq_const he
  refine ⟨by simpa using ArgsEq.nil, fun r hr => absurd hr (Nat.not_lt_zero _), ?_⟩
  obtain ⟨_, hpi⟩ := ctorPi_typed hc hls hlen
  have e : ctorRest d T c ls [] = ctorPi d T c ls :=
    (closed_of_nil hpi).subst_eq Subst.Fixes.zero
  rw [e]; exact h hc hls hlen

theorem subst_lift_inst {X a : VExpr} {σ : Subst} :
    (X.subst σ.lift).inst a = X.subst (σ.cons a) := by
  rw [inst_eq, subst_subst]
  congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => simp [Subst.comp, Subst.lift, Subst.one, Subst.cons]

/-- **An application of a constructor's spine to one more argument**: the Π-type's domain is the
telescope's next entry, which types the argument, and the codomain at the argument has only
approximants of the rest. -/
theorem CtorSF.app {Γ : List VExpr} (hΓ : ⊢ Γ) {f A B a : VExpr} {u v : VLevel}
    (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) (hPB : B.Pinned (A :: Γ))
    (ha : Γ ⊢ a : A) (hTA : TypedAt Γ A .type) (hCA : CodeAt Γ A) (hsa : SoundTy Γ a A)
    (hCB : CodeAt Γ (B.inst a)) (hf : CtorSF Γ f (.forallE A B)) :
    CtorSF Γ (.app f a) (B.inst a) := by
  intro cn ls L d t₀ T c he hc hls hlen hL
  obtain ⟨args, rfl, rfl⟩ := app_eq_appN_const he
  simp only [List.length_append, List.length_singleton] at hL
  have hr : args.length < (ctorArgTys d c ls).length := by omega
  obtain ⟨hargs, hsound, hincl⟩ := hf rfl hc hls hlen (by omega)
  have hdrop := List.drop_eq_getElem_cons hr
  have hrest : ctorRest d T c ls args = .forallE
      ((ctorArgTys d c ls)[args.length].subst (Subst.dflt.consList args))
      ((VExpr.foralls ((ctorArgTys d c ls).drop (args.length + 1))
        (.appN (.const T.name ls) (ctorResArgs d c ls))).subst (Subst.dflt.consList args).lift) := by
    simp only [ctorRest, hdrop, VExpr.foralls, VExpr.subst]
  rw [hrest] at hincl
  have hlab := (hincl.forallE_label hΓ hA hB).1
  have hdom := hincl.forallE_dom hA hB hTA hCA
  have hcod := hincl.forallE_cod hΓ hA hB hPB ha hTA hsa hCB hlab
  have hte : teleEntry (ctorArgTys d c ls) args.length = (ctorArgTys d c ls)[args.length] := by
    simp [teleEntry, List.getElem?_eq_getElem hr]
  refine ⟨?_, fun r hr' => ?_, ?_⟩
  · have hsplit : (ctorArgTys d c ls).take args.length ++ (ctorArgTys d c ls)[args.length] ::
        (ctorArgTys d c ls).drop (args.length + 1) = ctorArgTys d c ls := by
      rw [← hdrop, List.take_append_drop]
    obtain ⟨_, hR⟩ := tele_entry (hsplit ▸ (show ⊢ (ctorArgTys d c ls).reverse from hc.tele' hls))
    rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hr]
    exact hargs.snoc hR (hlab.defeqDF ha)
  · simp only [List.length_append, List.length_singleton] at hr'
    rcases Nat.lt_or_ge r args.length with hr'' | hr''
    · have e1 : (args ++ [a]).getD r default = args.getD r default := by
        simp [List.getD, List.getElem?_append_left hr'']
      have e2 : (args ++ [a]).take r = args.take r := List.take_append_of_le_length (by omega)
      rw [e1, e2]; exact hsound r hr''
    · obtain rfl : r = args.length := by omega
      have e1 : (args ++ [a]).getD args.length default = a := by simp [List.getD]
      have e2 : (args ++ [a]).take args.length = args := by simp
      rw [e1, e2, hte]
      exact (SoundTyT.of hsa hTA).incl hdom hlab
  · have e : ctorRest d T c ls (args ++ [a]) =
        ((VExpr.foralls ((ctorArgTys d c ls).drop (args.length + 1))
          (.appN (.const T.name ls) (ctorResArgs d c ls))).subst
            (Subst.dflt.consList args).lift).inst a := by
      rw [subst_lift_inst, ← Subst.consList_concat]
      simp only [ctorRest, List.length_append, List.length_singleton]
    rw [e]; exact hcod

/-! ## Structures -/

/-- **A saturated approximant of a term typed at a structure's type former**, when informative, is
the structure's constructor shape at levels and labels related to the type's parameters and the
term's projections (`ProjNamed`), whose fields are the term's projections' approximants. -/
theorem saturated_ctor {Γ : List VExpr} {s d t T c ls As e}
    (h1 : LModel.env.inducts s = some (d, t)) (h2 : d.types[t]? = some T) (h3 : T.ctors = [c])
    (hI : T.indices = []) (hrec : d.isRec = false) (h5 : ∀ l ∈ ls, l.WF LModel.U)
    (h6 : ls.length = d.uvars) (h7 : As.length = d.params.length)
    (hAll : ∀ k < c.fields.length, d.ProjAllowed c ls k)
    (_he : Γ ⊢ e : .appN (.const s ls) As)
    {Δ σ ρ} (hAdm : Adm Δ Γ σ ρ) {x' ae : TShape} (hx' : Interp Δ Γ e σ ρ x')
    (hae : Interp Δ Γ (.appN (.const s ls) As) σ ρ ae)
    (hSl : TShape.Slot Δ ((VExpr.appN (.const s ls) As).subst σ) ae (e.subst σ) x')
    (hnb : x'.2 ≠ .bot) :
    ∃ j ls' ps' fl' fv', x' = Shape.T (n := j+1) (.ctor c.name ls' ps' fl' fv') ∧
      Shape.WF (n := j+1) Δ (.ctor c.name ls' ps' fl' fv') ∧ CtorSpec c.name d t T c ∧
      (Univ.mk (d.level.inst ls)).rel = true ∧ CtorLabelEq Δ c.name ls' ps' fl' c.name ls (As.map (·.subst σ))
        (VExpr.projs s c.fields.length (e.subst σ)) ∧
      ∀ i (y : TShape), (Shape.T (n := j+1) (.ctor c.name ls' ps' fl' fv')).fields[i]? = some y →
        Interp Δ Γ (.proj s i e) σ ρ y := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hty := hSl.1.hasType
  have hnba : ae.2 ≠ .bot := fun h => hnb (hty.bot_r hΔ h)
  obtain ⟨m₀, hm₀, hm₀I⟩ := Interp.head_of_appN _ hae hnba
  obtain ⟨T₀, hT₀⟩ := IndSpec.of_interp h1 hm₀I hm₀
  cases hT₀.type.symm.trans h2
  have hT := hT₀
  have hargs : As.length = (indArgTys d T ls).length := by simp [indArgTys, hI, h7]
  obtain ⟨xs, fc₀, hxsw, hXs, hAΔ, hfcI, hfcT, hlea⟩ :=
    le_indAtomF_of_interp' hT h5 h6 hΔ W hargs hae hnba
  rcases TShape.le_indAtomF hΔ hlea with hb | ⟨ka, ls₂, as₂, fc₂, rfl, hl₂, hfc₂⟩
  · exact absurd hb hnba
  have hty₀ := hty
  cases hty with
  | bot => exact absurd rfl hnb
  | @ctor n₁ _ cn ls' ps' fl' fv' _ _ _ _ d₁ t₁ T₁ c₁ hw hwi hfcT₂ hc hn hpl hrel =>
  obtain ⟨rfl, rfl, rfl⟩ := hT.unique (hn ▸ hc.1.ind)
  obtain rfl : c = c₁ := by have := hc.1.mem; rw [h3] at this; exact (List.mem_singleton.1 this).symm
  obtain rfl : c.name = cn := hc.1.name
  obtain ⟨-, -, d₀, t₀, T₀', c₀, hc₀, hls', -, hlen', hp', -, hfl', -, Wf'⟩ := hw.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₀
  have hfvl : fv'.length = fl'.length := hw.2.1
  -- the constructor is a structure's with η, so the shape has an informative field
  have hne : c.fields ≠ [] := by
    rcases hw.2.2.2 with ⟨x, hx, -⟩ | heta
    · intro h0
      have : fv' = [] := List.eq_nil_of_length_eq_zero (by rw [hfvl, hfl', h0]; rfl)
      subst this; cases hx
    · exact absurd ⟨d, t, T, c, hc, by simp [h3], hI, hrec⟩ heta
  have hfl0 : fl' ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← hfl', h]; rfl))
  -- the parameters: the shape's, the code's and the type's
  obtain ⟨hlv, hps⟩ := hpl h3 hne
  have hls₂ : ∀ l ∈ ls₂, l.WF LModel.U := by obtain ⟨-, -, _, _, _, -, h, -⟩ := hl₂; exact h
  have hp2 := hl₂.params hT
  have hAσ : (As.map (·.subst σ)).length = d.params.length := by simp [h7]
  rw [List.take_of_length_le (Nat.le_of_eq hAσ)] at hp2
  have hp2' := SubstEq.instL_congr hΔ hls₂ hls' (forall₂_equiv_symm hlv) hT.params_tele
    (by rw [List.map_reverse]; exact hp2)
  rw [List.map_reverse] at hp2'
  have Wps := hps.trans hΔ hp2'
  have heq' : List.Forall₂ (· ≈ ·) ls' ls := forall₂_equiv_trans hlv hl₂.2.1
  have hte : ctorTele d c ls' = ((c.fields.map (·.type)).map (·.instL ls')).reverse ++
      (d.params.map (·.instL ls')).reverse := by
    simp [ctorTele, ctorArgTys, List.map_append, List.reverse_append]
  have Wmix : SubstEq Δ (Subst.dflt.consList (ps' ++ fl'))
      (Subst.dflt.consList (As.map (·.subst σ) ++ fl')) (ctorTele d c ls') := by
    rw [hte, Subst.consList_append, Subst.consList_append]
    rw [hte, Subst.consList_append] at Wf'
    exact SubstEq.splice Wps (by simpa using hfl') Wf'
  have hlabX : CtorLabelEq Δ c.name ls' ps' fl' c.name ls (As.map (·.subst σ)) fl' :=
    ⟨rfl, heq', d, t, T, c, hc, hls', h5, hlen', hp', hAσ, hfl', hfl', Wmix⟩
  have Wp : SubstEq Δ (Subst.dflt.consList (As.map (·.subst σ)))
      (Subst.dflt.consList (As.map (·.subst σ))) (d.params.map (·.instL ls)).reverse := by
    have := hAΔ.2.2
    simpa [indArgTys, hI] using this
  -- the labels are the term's projections
  cases hSl.1 with
  | base hnb' => exact absurd trivial hnb'
  | ind _ _ _ _ _ hpn =>
  have hPN := hpn (e.subst σ) rfl
  have hL : ∀ i < c.fields.length, ∃ l', fl'[i]? = some l' ∧
      Δ ⊢ .proj s i (e.subst σ) ≡ l' : c.fieldTy ls (As.map (·.subst σ)) (fl'.take i) := by
    intro i hi
    obtain ⟨li, hli⟩ : ∃ li, fl'[i]? = some li := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have H := hPN c.name ls' ps' d t T c rfl hc h3 Δ .id hΔ (SubstEq.id hΔ)
      i li hli fun j hj => (hAll j (by omega)).congr (forall₂_equiv_symm heq')
    simp only [VExpr.subst_id] at H
    rw [hn] at H
    exact ⟨li, hli, (hlabX.field hΔ hc hli hli).1.defeqDF H⟩
  have Wpf := hT.projs_fields h3 h5 hΔ Wp c.fields.length (Nat.le_refl _) hL
  rw [List.take_of_length_le (by omega)] at Wpf
  have hlabP : CtorLabelEq Δ c.name ls (As.map (·.subst σ)) fl' c.name ls (As.map (·.subst σ))
      (VExpr.projs s c.fields.length (e.subst σ)) := by
    refine ⟨rfl, forall₂_equiv_refl ls, d, t, T, c, hc, h5, h5, h6, hAσ, hAσ, hfl', by simp, ?_⟩
    have := Wpf.symm hΔ
    simpa [ctorTele, ctorArgTys, List.map_append, List.reverse_append, List.map_reverse,
      List.map_map, Function.comp_def, Subst.consList_append] using this
  refine ⟨n₁, ls', ps', fl', fv', rfl, hw, hc, (ind_rel_congr hl₂.2.1).trans hrel,
    hlabX.trans hΔ hlabP, fun i y hy => ?_⟩
  have hi : i < c.fields.length := by
    have := (List.getElem?_eq_some_iff.1 hy).1; simp [TShape.fields] at this; omega
  have hwy := (TShape.fields_wf (x := Shape.T (n := n₁+1) (.ctor c.name ls' ps' fl' fv')) hw _
    (List.mem_of_getElem? hy)).1
  refine .proj hx' hy (fun cn₂ ls₃ ps₃ d₃ t₃ T₃ c₃ hh hc₃ => ?_) (.refl hwy)
  simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₃
  exact fun j hj => (hAll j (by omega)).congr (forall₂_equiv_symm heq')

/-! ## `projIota` -/

theorem TShape.fields_of_bot {x : TShape} (h : x.2 = .bot) : x.fields = [] := by
  obtain ⟨n, s⟩ := x
  change s = .bot at h; subst h
  cases n <;> rfl

/-- **A projection of a constructor application has the projected field's approximants**: below
it is a field of a constructor shape of the application, below the field argument's approximant
(`spine_invI`); conversely the application has a constructor shape whose field is above a given
approximant of the argument (`ctorApp_teleN`). -/
theorem projIota_soundEq {Γ : List VExpr} {s d t T c k f fs a ls As X}
    (h4 : c.fields[k]? = some f) (h5 : fs[k]? = some a)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (h7 : As.length = d.params.length) (h8 : fs.length = c.fields.length)
    (hP : d.ProjAllowed c ls k) (hnz : ¬f.level.inst ls ≈ .zero)
    (hc : CtorSpec c.name d t T c) (hδ : LModel.δ c.name = none)
    (hi : LModel.env.inducts c.name = none)
    (hpin : ∀ r < (ctorArgTys d c ls).length,
      (teleEntry (ctorArgTys d c ls) r).Pinned (teleCtx (ctorArgTys d c ls) r))
    (hsf : CtorSF Γ (.appN (.const c.name ls) (As ++ fs)) X) :
    SoundEq Γ (.proj s k (.appN (.const c.name ls) (As ++ fs))) a := by
  intro Δ σ ρ hAdm m
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hal : (As ++ fs).length = (ctorArgTys d c ls).length := by simp [h7, h8]
  obtain ⟨hargs, hsound, -⟩ := hsf rfl hc hls hlen (Nat.le_of_eq hal)
  rw [hal, List.take_of_length_le (Nat.le_refl _)] at hargs
  have hk : k < c.fields.length := (List.getElem?_eq_some_iff.1 h4).1
  have ha : (As ++ fs)[d.params.length + k]? = some a := by
    rw [List.getElem?_append_right (by omega), show d.params.length + k - As.length = k by omega, h5]
  -- the instance is not a proposition
  have hnn : ¬¬(d.level.inst ls).IsNeverZero := fun h => hnz ((hP h).1 f (by rw [List.getOpt_eq_getElem?]; exact h4))
  have hrel : (Univ.mk (d.level.inst ls)).rel = true := by
    simp only [Univ.rel_mk]
    cases h0 : (d.level.inst ls).isZero
    · rfl
    · exact absurd (fun hn => hn [] (congrFun (VLevel.isZero_iff.1 h0) [])) hnn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | bot => exact .bot
    | proj hx hy _ hle =>
    obtain ⟨c', xs, -, -, hxs, hc', hlec'⟩ := spine_invI (hc.curriedOut hls hlen _)
      (hc.curriedOut_compat hls hlen _) (hc.tele' hls) hΔ W (ctorConst_base hc hδ hi) _
      (Nat.le_of_eq hal) (by rw [hal, List.take_of_length_le (Nat.le_refl _)]; exact hargs) hx
    rw [hal, List.drop_length] at hc'
    rcases hc' with hb | ⟨-, K, ls₁, ps₁, fl₁, fv₁, rfl, -, -, hfv⟩
    · simp [TShape.fields_of_bot (TShape.le_bot hΔ hb hlec')] at hy
    obtain ⟨w, hw, hyw⟩ := hlec'.field hΔ hy
    simp only [TShape.fields, List.getElem?_map, Option.map_eq_some_iff] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨b, hb, hzb⟩ := forall₂_getElem?_left hfv hz
    rw [List.getElem?_drop] at hb
    obtain ⟨b', hb', hab'⟩ := forall₂_getElem?_left hxs ha
    cases hb.symm.trans hb'
    exact hab'.mono hΔ (hle.trans hΔ (hyw.trans hΔ hzb))
  · refine match Shape.decIsBot m.2 with
      | .isTrue hb => .of_bot (h.wf.eq_bot_of_isBot hb)
      | .isFalse hnb => ?_
    have hnb' : m.2 ≠ .bot := fun e => hnb (e ▸ Shape.isBot_bot)
    let ys := (List.range (As ++ fs).length).map fun r =>
      if r = d.params.length + k then m else TShape.bot
    have hys : ys.length = (As ++ fs).length := by simp [ys]
    have hyr : ∀ r < (As ++ fs).length, ys.getD r TShape.bot =
        if r = d.params.length + k then m else TShape.bot := by
      intro r hr
      simp only [ys, List.getD, List.getElem?_map, List.getElem?_range hr, Option.map_some,
        Option.getD_some]
    have hy : ∀ r < (As ++ fs).length,
        Interp Δ Γ ((As ++ fs).getD r default) σ ρ (ys.getD r TShape.bot) := by
      intro r hr
      rw [hyr r hr]
      split
      · subst_vars; rw [List.getD, ha]; exact h
      · exact .bot
    have hkl : d.params.length + k < (As ++ fs).length := by simp [h7, h8]; omega
    obtain ⟨K, fv, hX, -, hfle, -⟩ := ctorApp_teleN hAdm hc hδ hi hls hlen hrel hargs
      (fun r hr => hsound r (by rw [hal]; exact hr)) hpin hys hy
      (.inr ⟨d.params.length + k, by omega, by rw [hys]; exact hkl,
        by rw [hyr _ hkl, ite_eq_left rfl]; exact hnb'⟩)
    have hyk : (ys.drop d.params.length)[k]? = some m := by
      simp only [ys, List.getElem?_drop, List.getElem?_map, List.getElem?_range hkl,
        Option.map_some, ite_true]
    obtain ⟨z, hz, hmz⟩ := forall₂_getElem?_left hfle hyk
    refine .proj hX (y := z.T) (by simp [TShape.fields, hz])
      (fun cn₂ ls₂ ps₂ d₂ t₂ T₂ c₂ hh hc₂ => ?_) hmz
    simp only [TShape.ctorHead, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, -⟩ := hh
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₂
    exact fun j _ hn => absurd hn hnn

/-! ## `projEta` -/

theorem CtorLabelEq.fs_length {Δ : List VExpr} {cn cn' : Name} {ls ls' : List VLevel}
    {ps fs ps' fs' : List VExpr} (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') {d t T c}
    (hc : CtorSpec cn d t T c) : fs.length = c.fields.length := by
  obtain ⟨-, -, d₂, t₂, T₂, c₂, hc₂, -, -, -, -, -, hfl, -, -⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₂
  exact hfl

/-- **A structure's term has the approximants of its constructor at its projections**: a saturated
informative approximant of the term is the constructor shape at the projections, whose fields
approximate them, so the constructor application has a shape above it (`ctorApp_teleN`);
conversely a constructor shape of the application is below one of the term, the join of the
term's approximants its fields' projections are read off, saturated (`saturated_ctor`). -/
theorem projEta_soundEq {Γ : List VExpr} (hΓ : ⊢ Γ) {s d t T c ls As e X}
    (h1 : LModel.env.inducts s = some (d, t)) (h2 : d.types[t]? = some T) (h3 : T.ctors = [c])
    (hI : T.indices = []) (hrec : d.isRec = false) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (h7 : As.length = d.params.length)
    (hAll : ∀ k < c.fields.length, d.ProjAllowed c ls k)
    (he : Γ ⊢ e : .appN (.const s ls) As) (ihe : SoundTy Γ e (.appN (.const s ls) As))
    (hc : CtorSpec c.name d t T c) (hδ : LModel.δ c.name = none)
    (hi : LModel.env.inducts c.name = none)
    (hpin : ∀ r < (ctorArgTys d c ls).length,
      (teleEntry (ctorArgTys d c ls) r).Pinned (teleCtx (ctorArgTys d c ls) r))
    (hsf : CtorSF Γ (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e)) X) :
    SoundEq Γ e (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e)) := by
  intro Δ σ ρ hAdm m
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  have hal : (As ++ VExpr.projs s c.fields.length e).length = (ctorArgTys d c ls).length := by
    simp [h7]
  obtain ⟨hargs, hsound, -⟩ := hsf rfl hc hls hlen (Nat.le_of_eq hal)
  rw [hal, List.take_of_length_le (Nat.le_refl _)] at hargs
  have hη : IsEtaCtor c.name := ⟨d, t, T, c, hc, by simp [h3], hI, hrec⟩
  have htake : (As ++ VExpr.projs s c.fields.length e).take d.params.length = As := by
    rw [← h7]; exact List.take_left' rfl
  have hdrop : (As ++ VExpr.projs s c.fields.length e).drop d.params.length =
      VExpr.projs s c.fields.length e := by
    rw [← h7]; exact List.drop_left' rfl
  have hlabs : ((As ++ VExpr.projs s c.fields.length e).take d.params.length).map (·.subst σ) =
        As.map (·.subst σ) ∧
      ((As ++ VExpr.projs s c.fields.length e).drop d.params.length).map (·.subst σ) =
        VExpr.projs s c.fields.length (e.subst σ) := by
    rw [htake, hdrop]; exact ⟨rfl, VExpr.projs_subst⟩
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · refine match Shape.decIsBot m.2 with
      | .isTrue hb => .of_bot (hm.wf.eq_bot_of_isBot hb)
      | .isFalse hnb => ?_
    have hnb' : m.2 ≠ .bot := fun e => hnb (e ▸ Shape.isBot_bot)
    obtain ⟨m', ae, hm', hmm', hae, hSl⟩ := ihe hAdm hm
    obtain ⟨j, ls', ps', fl', fv', rfl, hw, hc', hrel, hlab, hfields⟩ :=
      saturated_ctor h1 h2 h3 hI hrec hls hlen h7 hAll he hAdm hm' hae hSl
        fun h => hnb' (TShape.le_bot hΔ h hmm')
    have hfvl : fv'.length = c.fields.length := hw.2.1.trans (hlab.fs_length hc')
    let ys := As.map (fun _ => TShape.bot) ++ fv'.map (·.T)
    have hys : ys.length = (As ++ VExpr.projs s c.fields.length e).length := by
      simp [ys, hfvl]
    have hyP : ys.drop d.params.length = fv'.map (·.T) := by
      rw [← h7]; exact List.drop_left' (by simp)
    have hy : ∀ r < (As ++ VExpr.projs s c.fields.length e).length,
        Interp Δ Γ ((As ++ VExpr.projs s c.fields.length e).getD r default) σ ρ
          (ys.getD r TShape.bot) := by
      intro r hr
      rcases Nat.lt_or_ge r As.length with hr' | hr'
      · have : ys.getD r TShape.bot = TShape.bot := by
          rw [List.getD, List.getElem?_append_left (by simpa using hr'), List.getElem?_map,
            List.getElem?_eq_getElem hr']; rfl
        rw [this]; exact .bot
      · have hr2 : r - As.length < c.fields.length := by simp at hr; omega
        have e1 : (As ++ VExpr.projs s c.fields.length e).getD r default =
            .proj s (r - As.length) e := by
          simp [List.getD, List.getElem?_append_right hr', VExpr.projs, hr2]
        have e2 : ys.getD r TShape.bot = (fv'.map (·.T)).getD (r - As.length) TShape.bot := by
          simp [ys, List.getD, List.getElem?_append_right (show (As.map _).length ≤ r by simpa)]
        rw [e1, e2]
        refine hfields _ _ ?_
        simp [TShape.fields, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (show r - As.length < fv'.length by omega)]
    have heta : ∃ r, d.params.length ≤ r ∧ r < ys.length ∧ (ys.getD r TShape.bot).2 ≠ .bot := by
      rcases hw.2.2.2 with ⟨x, hx, hxb⟩ | h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        refine ⟨d.params.length + i, by omega, by rw [hys]; simp [h7]; omega, fun hb => hxb ?_⟩
        have : ys.getD (d.params.length + i) TShape.bot = fv'[i].T := by
          rw [List.getD, List.getElem?_append_right (by simp [h7]), List.getElem?_map]
          simp [h7, hi]
        rw [this] at hb
        have hb' : fv'[i] = .bot := hb
        rw [hb']; exact Shape.isBot_bot
      · exact absurd hη h
    obtain ⟨K, fv, hX, -, hfle, -⟩ := ctorApp_teleN hAdm hc hδ hi hls hlen hrel hargs
      (fun r hr => hsound r (by rw [hal]; exact hr)) hpin hys hy (.inr heta)
    rw [hlabs.1, hlabs.2] at hX
    rw [hyP] at hfle
    have hle := TShape.ctor_le_ctor hΔ hlab (Forall₂.map_left_iff.1 hfle) hw
    exact hX.mono hΔ (hmm'.trans hΔ hle)
  · refine match Shape.decIsBot m.2 with
      | .isTrue hb => .of_bot (hm.wf.eq_bot_of_isBot hb)
      | .isFalse hnb => ?_
    have hnb' : m.2 ≠ .bot := fun e => hnb (e ▸ Shape.isBot_bot)
    obtain ⟨c', xs, hwc', -, hxs, hc', hlec'⟩ := spine_invI (hc.curriedOut hls hlen _)
      (hc.curriedOut_compat hls hlen _) (hc.tele' hls) hΔ W (ctorConst_base hc hδ hi) _
      (Nat.le_of_eq hal) (by rw [hal, List.take_of_length_le (Nat.le_refl _)]; exact hargs) hm
    rw [hal, List.drop_length] at hc'
    rcases hc' with hb | ⟨-, K, ls₁, ps₁, fl₁, fv₁, rfl, hlab₁, -, hfv⟩
    · exact absurd (TShape.le_bot hΔ hb hlec') hnb'
    rw [← List.map_take, ← List.map_drop, hlabs.1, hlabs.2] at hlab₁
    have hfvl : fv₁.length = c.fields.length := hwc'.2.1.trans (hlab₁.fs_length hc)
    -- an approximant of the term for each field
    have hz : ∀ i < c.fields.length, ∃ z, Interp Δ Γ e σ ρ z ∧
        ∀ w, (xs.drop d.params.length)[i]? = some w →
          w.2 = .bot ∨ ∃ y, z.fields[i]? = some y ∧ w.LE Δ y := by
      intro i hi
      have hai : (As ++ VExpr.projs s c.fields.length e)[d.params.length + i]? =
          some (.proj s i e) := by
        rw [List.getElem?_append_right (by omega), show d.params.length + i - As.length = i by omega]
        simp [VExpr.projs, hi]
      obtain ⟨w, hw1, hw2⟩ := forall₂_getElem?_left hxs hai
      rw [← List.getElem?_drop] at hw1
      cases hw2 with
      | bot => exact ⟨TShape.bot, .bot, fun w' h => by
          cases hw1.symm.trans h; exact .inl rfl⟩
      | proj hz hy _ hle => exact ⟨_, hz, fun w' h => by
          cases hw1.symm.trans h; exact .inr ⟨_, hy, hle⟩⟩
    obtain ⟨Z, hZ⟩ := finite_choice c.fields.length hz
    obtain ⟨S, hwS, hS, hZS⟩ := Interp.list_ub hΓ he hΔ W hwρ (List.range c.fields.length)
      (ms := Z) fun i hi => (hZ i (List.mem_range.1 hi)).1
    -- the constructor shape has an informative field, so the bound is informative
    have hnbS : S.2 ≠ .bot := by
      rcases hwc'.2.2.2 with ⟨x, hx, hxb⟩ | h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi' : i < c.fields.length := by omega
        obtain ⟨w, hw, hxw⟩ := forall₂_getElem?_left hfv (List.getElem?_eq_getElem hi)
        rcases (hZ i hi').2 w hw with hb | ⟨y, hy, hwy⟩
        · have : fv₁[i] = .bot := TShape.le_bot hΔ hb hxw
          exact absurd (by rw [this]; exact Shape.isBot_bot) hxb
        · intro hb
          obtain ⟨y', hy', -⟩ := (hZS i (List.mem_range.2 hi')).field hΔ hy
          simp [TShape.fields_of_bot hb] at hy'
      · exact absurd hη h
    obtain ⟨S', ae, hS', hSS', hae, hSl⟩ := ihe hAdm hS
    obtain ⟨j, ls', ps', fl', fv', rfl, hw', -, -, hlab', -⟩ :=
      saturated_ctor h1 h2 h3 hI hrec hls hlen h7 hAll he hAdm hS' hae hSl
        fun h => hnbS (TShape.le_bot hΔ h hSS')
    have hfvl' : fv'.length = c.fields.length := hw'.2.1.trans (hlab'.fs_length hc)
    have hf : List.Forall₂ (fun a b => TShape.LE Δ a.T b.T) fv₁ fv' := by
      refine Forall₂.of_getElem' (by omega) fun i h1' h2' => ?_
      have hi : i < c.fields.length := by omega
      obtain ⟨w, hw, hxw⟩ := forall₂_getElem?_left hfv (List.getElem?_eq_getElem h1')
      rcases (hZ i hi).2 w hw with hb | ⟨y, hy, hwy⟩
      · exact TShape.bot_le' (TShape.le_bot hΔ hb hxw)
      · obtain ⟨y', hy', hyy'⟩ := (hZS i (List.mem_range.2 hi)).field hΔ hy
        obtain ⟨y'', hy'', hyy''⟩ := hSS'.field hΔ hy'
        simp only [TShape.fields, List.getElem?_map, List.getElem?_eq_getElem h2',
          Option.map_some, Option.some.injEq] at hy''
        subst hy''
        exact hxw.trans hΔ (hwy.trans hΔ (hyy'.trans hΔ hyy''))
    have hle := TShape.ctor_le_ctor hΔ (hlab₁.trans hΔ (hlab'.symm hΔ)) hf hwc'
    exact hS'.mono hΔ (hlec'.trans hΔ hle)

/-- A telescope's `Pinned` is each entry's, in the context of the entries before it. -/
theorem Pinned.foralls_entries {B : VExpr} : ∀ {Ts Γ : List VExpr}, (VExpr.foralls Ts B).Pinned Γ →
    ∀ r < Ts.length, (teleEntry Ts r).Pinned ((Ts.take r).reverse ++ Γ)
  | [], _, _, r, hr => absurd hr (Nat.not_lt_zero _)
  | T₀ :: Ts, Γ, h, 0, _ => by simpa [teleEntry] using h.2.1
  | T₀ :: Ts, Γ, h, r + 1, hr => by
    have := Pinned.foralls_entries h.2.2 r (by simpa using hr)
    simpa [teleEntry] using this

/-- **The entries of a constructor's telescope are pinned**, when its type is. -/
theorem ctorPi_entries_pinned {d : VInductDecl} {T : VInductiveType} {c : VConstructor}
    {ls : List VLevel} (h : (ctorPi d T c ls).Pinned []) :
    ∀ r < (ctorArgTys d c ls).length,
      (teleEntry (ctorArgTys d c ls) r).Pinned (teleCtx (ctorArgTys d c ls) r) := fun r hr => by
  simpa [teleCtx] using Pinned.foralls_entries h r hr

end Lean4Lean.Labelled
