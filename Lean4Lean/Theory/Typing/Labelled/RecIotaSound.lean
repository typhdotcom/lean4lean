import Lean4Lean.Theory.Typing.Labelled.TeleInputs

/-! # The iota rules of a recursor, from right to left

Below the minor premise's application, at an admissible stage of the iota rule's binders, every
approximant is one of the recursor at the constructor (`iota_from`). The approximant is saturated
(`SoundTy` of the right side), and a one-path recursor shape is built along the arguments, with
the binders' slots as inputs, the constructor shape at the fields' slots as the major premise's,
and the saturated approximant as its leaf.

The index entries need inputs hereditarily typed at the index types' codes, and the leaf's code is
read through them. They come from the motive's slot: a lookup in a shape named at a Π-code only
reaches entries whose inputs are named at the code's domain, so an argument's approximant lowers to
the join of those inputs without changing the lookup (`lookup_lower`), one index at a time
(`spine_lower`); the domain codes, read in the motive's telescope, move to the recursor's
(`Interp.relift`), and the lookups replay along the recursor's conclusion. With `iota_to` and the
binders lifted back (`sound_lams_eq`), the iota rule is sound (`iota_soundEq`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- **A lookup in a shape named at a Π-code, at a typed input.** The query's approximant is above
one named at the code's domain at which the lookup reaches a value above the given one, itself
named at a lookup in the code's codomain graph, an approximant of the codomain. -/
theorem lookup_lower {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {D B : VExpr} {u v : VLevel}
    (hΓD : ⊢ (D :: Γ)) (hD : Γ ⊢ D : .sort u) (hB : D :: Γ ⊢ B : .sort v)
    {σ ρ} (W : SubstEq Δ σ σ Γ) (hwρ : ρ.WF Δ Γ)
    {P : TShape} (hP : Interp Δ Γ (.forallE D B) σ ρ P)
    {nG : Nat} {AG : VExpr} {gG : ShapeFun nG}
    (hG : P.Named Δ (Shape.T (n := nG+1) (.lam AG gG)))
    {tm : VExpr} (htm : Δ ⊢ tm : D.subst σ) {y w : TShape} (hy : y.WF Δ)
    (hev : TEvaluates Δ gG AG tm y w) :
    TyEq Δ AG (D.subst σ) ∧ ∃ x d w' P', x.LE Δ y ∧ Interp Δ Γ D σ ρ d ∧
      d.HasType Δ .type ∧ d.Slot Δ (D.subst σ) tm x ∧ TEvaluates Δ gG AG tm x w' ∧
      w.LE Δ w' ∧ P'.Named Δ w' ∧ Interp Δ (D :: Γ) B (σ.cons tm) (ρ.push x) P' := by
  cases hG with
  | base hnb hty _ => cases hty with | lam => exact absurd trivial hnb
  | ind hty => cases hty
  | @pi _ nP A' B' dP fP _ cs hty hent hin hevc hout
  cases hty with
  | @lam _ _ _ _ _ _ _ _ _ G₀ hd hfo hwG hwPi hwG₀ hgG hG₀ev hG₀ty hlabG
  cases hP with
  | @forallE _ _ _ _ nc gc dc _ _ hAint hdty hwfc _ hbodyc hlePi
  obtain ⟨hPiLab, hdle, hcovc⟩ := hlePi.forallE_decomp hΔ hwfc (.refl hwfc.2.2.2.1)
  obtain ⟨_, hA'ty⟩ := hwPi.1
  have hDσ : Δ ⊢ D.subst σ : .sort u := hD.Lsubst hΔ W
  have hAG : TyEq Δ AG (D.subst σ) := hlabG.trans hPiLab.1
  have hwdc : TShape.WF Δ (Shape.T dc) (D.subst σ) := hwfc.2.2.1
  have hfPw : ∀ e ∈ fP, e.out.T.WF Δ := fun e he =>
    TShape.WF.T.2 (hwPi.2.2.2.1.1 e he).2.2.2.forget
  have hwout : ∀ e ∈ gG, e.out.T.WF Δ := fun e he => TShape.WF.T.2 (hwG.2.2.1.1 e he).2.2.2
  have key {w : TShape} (hw' : TEvaluates Δ gG AG tm y w) :
      ∃ x w' c, x.LE Δ y ∧ (Shape.T dc).Named Δ x tm ∧ TEvaluates Δ gG AG tm x w' ∧
        w.LE Δ w' ∧ TEvaluates Δ fP A' tm x c ∧ c.Named Δ w' := by
    induction hw' with
    | bot =>
      exact ⟨.bot, .bot, .bot, TShape.bot_le' rfl, .bot (.bot hdty), .bot, .refl trivial, .bot,
        .bot (.bot (.bot (.sort rfl)))⟩
    | @entry q hq hlabq hinq =>
      obtain ⟨pc, hpc, hpceq⟩ : ∃ pc ∈ cs, pc.1 = ⟨q.tm, q.inp.T, q.out.T⟩ := by
        have : (⟨q.tm, q.inp.T, q.out.T⟩ : Entry TShape) ∈
            (Shape.T (n := nG+1) (ShapeS.lam AG gG)).entries :=
          List.mem_map_of_mem (f := fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) hq
        rw [hent, List.mem_map] at this
        obtain ⟨pc, hpc, heq⟩ := this
        exact ⟨pc, hpc, heq⟩
      have hcode := hevc pc hpc
      have hdomq := hout pc hpc
      have hinp := hin pc hpc
      rw [hpceq] at hcode hdomq hinp
      have hqt : Δ ⊢ q.tm ≡ tm : D.subst σ := hAG.defeqDF hlabq.2
      have hwq : q.inp.T.WF Δ := TShape.WF.T.2 (hwG.2.2.1.1 q hq).2.2.1
      refine ⟨q.inp.T, q.out.T, pc.2, hinq, ?_, .entry q hq hlabq (.refl hwq), ?_,
        hcode.mono hΔ ⟨hPiLab.1.refl_l, hPiLab.1.symm.defeqDF hqt⟩ (.refl hwq), hdomq⟩
      · exact (hinp.mono_r hΔ hdle hdty).defeq hΔ hwdc hqt
      · exact .refl (TShape.WF.T.2 (hwG.2.2.1.1 q hq).2.2.2)
    | lower hle' _ ih =>
      obtain ⟨x, w', c, hx, hn, hv, hlew, hc, hd⟩ := ih
      exact ⟨x, w', c, hx, hn, hv, hle'.trans hΔ hlew, hc, hd⟩
    | @join w₁ w₂ hcj hv₁ hv₂ ih₁ ih₂
    obtain ⟨x₁, w₁', c₁, hx₁, hn₁, hv₁', hle₁, hc₁, hd₁⟩ := ih₁
    obtain ⟨x₂, w₂', c₂, hx₂, hn₂, hv₂', hle₂, hc₂, hd₂⟩ := ih₂
    have hcx : x₁.Compat Δ x₂ := TShape.Compat.of_common_upper hΔ hy hx₁ hx₂
    have hjx := TShape.le_join hΔ hn₁.wf.forget hn₂.wf.forget hcx
    have hxw : (x₁.join x₂).WF Δ := TShape.WF.join hΔ hcx hn₁.wf.forget hn₂.wf.forget
    have hv₁x := hv₁'.mono_inp hΔ hjx.1
    have hv₂x := hv₂'.mono_inp hΔ hjx.2
    have hc₁x := hc₁.mono_inp hΔ hjx.1
    have hc₂x := hc₂.mono_inp hΔ hjx.2
    have hcw : w₁'.Compat Δ w₂' :=
      TEvaluates.compat hΔ hwG.2.2.1.2 hxw hv₁x hv₂x
    have hcc : c₁.Compat Δ c₂ :=
      TEvaluates.compat hΔ hwPi.2.2.2.1.2 hxw hc₁x hc₂x
    have hc : TEvaluates Δ fP A' tm (x₁.join x₂) (c₁.join c₂) := .join hcc hc₁x hc₂x
    have hcty : (c₁.join c₂).HasType Δ .type := TEvaluates.tHasType hΔ (c := TShape.type) rfl hfo hc
    have hjc := TShape.le_join hΔ (hc₁.wf hΔ hfPw) (hc₂.wf hΔ hfPw) hcc
    have hj := TShape.le_join hΔ (hv₁'.wf hΔ hwout) (hv₂'.wf hΔ hwout) hcw
    refine ⟨x₁.join x₂, w₁'.join w₂', c₁.join c₂, TShape.join_le hΔ hx₁ hx₂,
      hn₁.join hΔ hcx hn₂, .join hcw hv₁x hv₂x,
      TShape.join_le hΔ (hle₁.trans hΔ hj.1) (hle₂.trans hΔ hj.2), hc, ?_⟩
    exact (hd₁.mono_r hΔ hjc.1 hcty).join hΔ hcw (hd₂.mono_r hΔ hjc.2 hcty)
  obtain ⟨x, w', c, hx, hn, hv, hlew, hc, hd⟩ := key hev
  have hxw : x.WF Δ := hn.wf.forget
  refine ⟨hAG, x, Shape.T dc, w', c, hx, hAint, hdty, ⟨hn, hwdc⟩, hv, hlew, hd, ?_⟩
  exact sound_graph_lookup hΓD hD hB hΔ W hbodyc hxw hwρ htm (.refl hDσ)
    ((hc.retype hPiLab.1).trans hΔ fun e he => (hcovc e he).retype hPiLab.1)

/-- A valuation extended by a list of slots, outermost first. -/
def Valuation.pushList (ρ : Valuation) (xs : List TShape) : Valuation := xs.foldl Valuation.push ρ

theorem Valuation.pushList_concat (ρ : Valuation) (xs : List TShape) (x : TShape) :
    ρ.pushList (xs ++ [x]) = (ρ.pushList xs).push x := by
  simp [Valuation.pushList]

theorem Valuation.WF.pushList {Δ : List VExpr} : ∀ {Γ : List VExpr} {ρ : Valuation}
    (Ds : List VExpr) (xs : List TShape), ρ.WF Δ Γ → xs.length = Ds.length →
    (∀ x ∈ xs, x.WF Δ) → (ρ.pushList xs).WF Δ (Ds.reverse ++ Γ)
  | _, _, [], [], h, _, _ => by simpa [Valuation.pushList] using h
  | _, _, D :: Ds, x :: xs, h, hl, hx => by
    have := Valuation.WF.pushList (Γ := D :: _) (ρ := Valuation.push _ x) Ds xs
      (h.push (hx x (.head _))) (by simpa using hl) (fun y hy => hx y (.tail _ hy))
    simpa [Valuation.pushList] using this

theorem take_succ_reverse {Ds : List VExpr} {i : Nat} (hi : i < Ds.length) :
    (Ds.take (i + 1)).reverse = Ds[i] :: (Ds.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp

/-- A shape named at an approximant of a Π-type, above a λ-shape, is a λ-shape. -/
theorem named_pi_lam {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {D B : VExpr} {σ ρ} {P G : TShape}
    (hP : Interp Δ Γ (.forallE D B) σ ρ P) (hG : P.Named Δ G) {n A g}
    (hFG : (Shape.T (n := n+1) (.lam A g)).LE Δ G) :
    ∃ nG AG gG, G = Shape.T (n := nG+1) (.lam AG gG) := by
  have hPpi : P.2 = .bot ∨ P.IsPi := by
    cases hP with
    | bot => exact .inl rfl
    | forallE _ _ _ _ _ hlep => exact TShape.isPi_or_bot_of_le hlep trivial
  rcases hPpi with hb | hpi
  · cases TShape.le_bot hΔ (hG.hasType.bot_r hΔ hb) hFG
  · cases hG with
    | base hnb => exact absurd hpi.isBinder hnb
    | ind => cases hpi
    | pi hty =>
      cases hty with
      | bot => cases TShape.le_bot hΔ rfl hFG
      | lam => exact ⟨_, _, _, rfl⟩

/-- **Lowering an application spine of a variable named at a Π-code**: every approximant of
`h as` is below a shape named at an approximant of the telescope's remainder, read at the
arguments' labels and at inputs below the arguments' approximants that are named at the
domains' codes; and the same lookups replay on any spine with those labels and inputs. -/
theorem spine_lower {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {Ds : List VExpr} {B : VExpr} {v : VLevel}
    (hctx : ⊢ (Ds.reverse ++ Γ)) (hB : Ds.reverse ++ Γ ⊢ B : .sort v)
    {σ ρ} (hwρ : ρ.WF Δ Γ)
    {h : VExpr} {G0 P0 : TShape} (hP0 : Interp Δ Γ (.foralls Ds B) σ ρ P0) (hG0 : P0.Named Δ G0)
    (hh : ∀ {F}, Interp Δ Γ h σ ρ F → F.LE Δ G0) (hG0w : G0.WF Δ) :
    ∀ (as : List VExpr), as.length ≤ Ds.length →
    SubstEq Δ (σ.consList (as.map (·.subst σ))) (σ.consList (as.map (·.subst σ)))
      ((Ds.take as.length).reverse ++ Γ) →
    ∀ {w}, Interp Δ Γ (.appN h as) σ ρ w →
    ∃ xs G P, xs.length = as.length ∧ (∀ x ∈ xs, x.WF Δ) ∧ w.LE Δ G ∧ G.WF Δ ∧
      P.Named Δ G ∧
      Interp Δ ((Ds.take as.length).reverse ++ Γ) (.foralls (Ds.drop as.length) B)
        (σ.consList (as.map (·.subst σ))) (ρ.pushList xs) P ∧
      (∀ i (hi : i < as.length) (hi' : i < xs.length) (hD : i < Ds.length), ∃ d,
        Interp Δ ((Ds.take i).reverse ++ Γ) Ds[i] (σ.consList ((as.take i).map (·.subst σ)))
          (ρ.pushList (xs.take i)) d ∧ d.HasType Δ .type ∧
        d.Slot Δ (Ds[i].subst (σ.consList ((as.take i).map (·.subst σ)))) (as[i].subst σ)
          xs[i] ∧ Interp Δ Γ as[i] σ ρ xs[i]) ∧
      ∀ {Γ₂ σ₂ ρ₂ f₂} (as₂ : List VExpr), as₂.length = as.length →
        Interp Δ Γ₂ f₂ σ₂ ρ₂ G0 →
        (∀ i (h₂ : i < as₂.length) (h : i < as.length), (as₂[i]).subst σ₂ = as[i].subst σ) →
        (∀ i (h₂ : i < as₂.length) (h : i < xs.length), Interp Δ Γ₂ as₂[i] σ₂ ρ₂ xs[i]) →
        (∀ i (h₂ : i < as₂.length) (hD : i < Ds.length), ∃ A₀, Γ₂ ⊢ as₂[i] : A₀ ∧
          TyEq Δ (A₀.subst σ₂) (Ds[i].subst (σ.consList ((as.take i).map (·.subst σ))))) →
        Interp Δ Γ₂ (.appN f₂ as₂) σ₂ ρ₂ G := by
  intro as
  induction as using snoc_induction with
  | nil =>
    intro _ _ w hw
    refine ⟨[], G0, P0, rfl, (fun x hx => nomatch hx), hh hw, hG0w, hG0, hP0,
      fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    intro Γ₂ σ₂ ρ₂ f₂ as₂ hl hf _ _ _
    rw [List.eq_nil_of_length_eq_zero hl]; exact hf
  | snoc as a ih =>
  intro hlen W w hw
  simp only [List.length_append, List.length_singleton] at hlen W ⊢
  have hi : as.length < Ds.length := hlen
  rw [List.map_append, List.map_singleton, Subst.consList_concat, take_succ_reverse hi,
    List.cons_append] at W
  have W' := W
  cases W' with | cons Wi hDty htm
  rw [appN_append_singleton] at hw
  cases hw with
  | bot =>
    obtain ⟨xs, -, -, hxl, hxw, -, -, -, -, hdom, -⟩ := ih (Nat.le_of_lt hi) Wi (w := TShape.bot) .bot
    refine ⟨xs ++ [TShape.bot], TShape.bot, TShape.bot,
      by simp only [List.length_append, List.length_singleton, hxl], ?_, TShape.bot_le' rfl,
      TShape.WF.bot (n := 0), .bot (.bot (.bot (.sort rfl))), .bot, ?_, ?_⟩
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact hxw x hx
      · rw [List.mem_singleton.1 hx]; exact TShape.WF.bot (n := 0)
    · intro i hi1 hi2 hD
      rcases Nat.lt_or_ge i as.length with hlt | hge
      · have := hdom i hlt (by omega) hD
        have hle : i ≤ as.length := Nat.le_of_lt hlt
        have hle' : i ≤ xs.length := by omega
        rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle',
          List.getElem_append_left hlt, List.getElem_append_left (show i < xs.length by omega)]
        exact this
      · obtain rfl : i = as.length := by omega
        have hxl' : xs.length = as.length := hxl
        rw [List.take_left' rfl, List.take_left' hxl', List.getElem_concat_length rfl,
          List.getElem_concat_length hxl'.symm]
        exact ⟨TShape.bot, .bot, .bot (.sort rfl), ⟨.bot (.bot (.bot (.sort rfl))), .bot_mem⟩, .bot⟩
    · intro Γ₂ σ₂ ρ₂ f₂ as₂ _ _ _ _ _; exact .bot
  | @app _ _ _ _ _ _ n g y w0 A hF hy hev hle hst =>
  obtain ⟨xs, G, P, hxl, hxw, hFG, hGw, hPG, hPI, hdom, hrep⟩ := ih (Nat.le_of_lt hi) Wi hF
  rw [List.drop_eq_getElem_cons hi, VExpr.foralls_cons] at hPI
  obtain ⟨nG, AG, gG, rfl⟩ := named_pi_lam hΔ hPI hPG hFG
  have hsplit : Ds.reverse ++ Γ =
      (Ds.drop (as.length + 1)).reverse ++ (Ds[as.length] :: ((Ds.take as.length).reverse ++ Γ)) := by
    have e := List.take_append_drop (as.length + 1) Ds
    calc Ds.reverse ++ Γ = (Ds.take (as.length + 1) ++ Ds.drop (as.length + 1)).reverse ++ Γ := by
          rw [e]
      _ = _ := by
        rw [List.reverse_append, take_succ_reverse hi]
        simp only [List.append_assoc, List.cons_append]
  rw [hsplit] at hctx hB
  have hΓD : ⊢ (Ds[as.length] :: ((Ds.take as.length).reverse ++ Γ)) := onCtx_append_right hctx
  have ⟨_, u, hDt⟩ := hΓD
  obtain ⟨_, hBr⟩ := foralls_typed (Ds.drop (as.length + 1)) hctx hB
  have hwρi : (ρ.pushList xs).WF Δ ((Ds.take as.length).reverse ++ Γ) :=
    Valuation.WF.pushList (Ds.take as.length) xs hwρ (by simp only [List.length_take]; omega) hxw
  have hwG : Shape.WF (n := nG+1) Δ (.lam AG gG) := hGw
  have hev' : TEvaluates Δ gG AG (a.subst σ) y w0 :=
    (hev.trans hΔ (hFG.lam_decomp hΔ hwG (.refl hwG.2.2.1))).retype (TShape.LE.lam_dom hFG)
  obtain ⟨hAG, x, d, w', P', hx, hdI, hdty, hdsl, hv, hlew, hP'n, hP'I⟩ :=
    lookup_lower hΔ hΓD hDt hBr Wi hwρi hPI hPG htm hy.wf hev'
  have hxw' : x.WF Δ := hdsl.1.wf.forget
  have hwout : ∀ e ∈ gG, e.out.T.WF Δ := fun e he => TShape.WF.T.2 (hwG.2.2.1.1 e he).2.2.2
  refine ⟨xs ++ [x], w', P', by simp only [List.length_append, List.length_singleton, hxl], ?_,
    hle.trans hΔ hlew, hv.wf hΔ hwout, hP'n, ?_, ?_, ?_⟩
  · intro z hz; rcases List.mem_append.1 hz with hz | hz
    · exact hxw z hz
    · rw [List.mem_singleton.1 hz]; exact hxw'
  · rw [List.map_append, List.map_singleton, Subst.consList_concat, take_succ_reverse hi,
      List.cons_append, Valuation.pushList_concat]
    exact hP'I
  · intro i hi1 hi2 hD
    rcases Nat.lt_or_ge i as.length with hlt | hge
    · have := hdom i hlt (by omega) hD
      have hle : i ≤ as.length := Nat.le_of_lt hlt
      have hle' : i ≤ xs.length := by omega
      rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle',
        List.getElem_append_left hlt, List.getElem_append_left (show i < xs.length by omega)]
      exact this
    · obtain rfl : i = as.length := by omega
      have hxl' : xs.length = as.length := hxl
      rw [List.take_left' rfl, List.take_left' hxl', List.getElem_concat_length rfl,
        List.getElem_concat_length hxl'.symm]
      exact ⟨d, hdI, hdty, hdsl, hy.mono hΔ hx⟩
  · intro Γ₂ σ₂ ρ₂ f₂ as₂ hl₂ hf₂ hlab hinp htyp
    obtain ⟨as₂, a₂, rfl⟩ : ∃ l b, as₂ = l ++ [b] := by
      rcases eq_nil_or_snoc as₂ with h | h
      · subst h; exact absurd hl₂ (by simp only [List.length_nil]; omega)
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl₂
    have hxl' : xs.length = as.length := hxl
    have hpre := hrep as₂ hl₂ hf₂
      (fun i h₂ h => by
        have := hlab i (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
          (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
        rwa [List.getElem_append_left h₂, List.getElem_append_left h] at this)
      (fun i h₂ h => by
        have := hinp i (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
          (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
        rwa [List.getElem_append_left h₂, List.getElem_append_left h] at this)
      (fun i h₂ hD => by
        have := htyp i (by first | omega | (simp only [List.length_append, List.length_singleton]; omega)) hD
        have hle : i ≤ as.length := by omega
        rwa [List.getElem_append_left h₂, List.take_append_of_le_length hle] at this)
    have ha₂ := hlab as.length (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
      (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
    have hx₂ := hinp as.length (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
      (by first | omega | (simp only [List.length_append, List.length_singleton]; omega))
    obtain ⟨A₀, hA₀, hA₀eq⟩ := htyp as.length
      (by first | omega | (simp only [List.length_append, List.length_singleton]; omega)) hi
    rw [List.getElem_concat_length hl₂.symm, List.getElem_concat_length rfl] at ha₂
    rw [List.getElem_concat_length hl₂.symm, List.getElem_concat_length hxl'.symm] at hx₂
    rw [List.getElem_concat_length hl₂.symm] at hA₀
    rw [List.take_left' rfl] at hA₀eq
    rw [appN_append_singleton]
    refine .app hpre hx₂ (by rw [ha₂]; exact hv) (.refl (hv.wf hΔ hwout)) ?_
    exact .of_typed hA₀ (hAG.trans hA₀eq.symm)

/-! ## One-path shapes fed by position -/

/-- `recApp_interp`, with each argument's input given with it. -/
theorem recApp_interp {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {rn d j Tj} {ls : List VLevel} (hr : RecSpecG rn d j Tj) (hδ : LModel.δ rn = none)
    (hi : LModel.env.inducts rn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.recUVars) {es : List (VExpr × TShape)}
    (hargs : ArgsEq Γ (recArgTys d j Tj ls) (es.map (·.1)) (es.map (·.1))) {leaf : TShape}
    (hlw : leaf.WF Δ) (hlnb : ¬ leaf.2.IsBot)
    (hg : ∀ p ∈ es, Interp Δ Γ p.1 σ ρ p.2 ∧ p.2.1 ≤ leaf.1)
    (hdom : ∀ r (hr : r < es.length), ∃ a,
      Interp Δ (teleCtx (recArgTys d j Tj ls) r) (teleEntry (recArgTys d j Tj ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    {q : Nat} {c : VConstructor} {fs : List VExpr}
    (hwit : ∀ xs, List.Forall₂ (fun x p => LiftOf leaf.1 x p.2) xs es →
      RecWitness Δ d j Tj ls (es.map (·.1.subst σ)) xs q c fs)
    (hleaf : ∀ xs, List.Forall₂ (fun x p => LiftOf leaf.1 x p.2) xs es →
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
        (iotaStage d (es.map (·.1.subst σ)) fs) (iotaVal d c.fields.length (fieldSrc d ls c) xs) leaf)
    {dc : TShape}
    (hcod : ∀ xs, List.Forall₂ (fun x p => LiftOf leaf.1 x p.2) xs es →
      Interp Δ (recArgTys d j Tj ls).reverse (recCod d j Tj)
        (Subst.dflt.consList (es.map (·.1.subst σ))) (Valuation.ofList xs) dc)
    (hcs : dc.HasType Δ .type ∧ dc.Slot Δ ((recCod d j Tj).subst
      (Subst.dflt.consList (es.map (·.1.subst σ))))
      (VExpr.appN (.const rn ls) (es.map (·.1.subst σ))) leaf) :
    Interp Δ Γ (.appN (.const rn ls) (es.map (·.1))) σ ρ leaf := by
  have hTs := hr.tele' hls
  have hel : es.length = (recArgTys d j Tj ls).length := by simpa using hargs.1
  have hgl : ∀ p ∈ es, p.2.WF Δ ∧ p.2.1 ≤ leaf.1 := fun p hp => ⟨(hg p hp).1.wf, (hg p hp).2⟩
  have hargsσ : ArgsEq Δ (recArgTys d j Tj ls) ([] ++ (es.map fun p => (p.1.subst σ, p.2)).map (·.1))
      ([] ++ (es.map fun p => (p.1.subst σ, p.2)).map (·.1)) := by
    simpa [Function.comp_def] using hargs.subst hΔ W
  obtain ⟨hw, hcT⟩ := onePath_spec hTs _ [] [] (es.map fun p => (p.1.subst σ, p.2)) leaf rfl
    (by rw [List.length_map]; exact hel) rfl hΔ hargsσ
    (fun p hp => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact hgl a ha) hlw hlnb
  obtain ⟨hEl, hEtm, hEinp, hEr⟩ := onePathEnts_map hΔ (Rs := recArgTys d j Tj ls) (pre := [])
    (L := es) (f := fun p => p.1.subst σ) (g := Prod.snd) (leaf := leaf) hel hgl
  have hz : (es.map fun p => (p.1.subst σ, p.2)).length = (recArgTys d j Tj ls).length := by
    rw [List.length_map]; exact hel
  have hEL : List.Forall₂ (fun x p => LiftOf leaf.1 x p.2)
      ((onePathEnts (recArgTys d j Tj ls) [] (es.map fun p => (p.1.subst σ, p.2)) leaf).map (·.inp))
      es :=
    Forall₂.map_left_iff.2 (forall₂_map_right (h := fun p : VExpr × TShape => (p.1.subst σ, p.2)) |>.1
      (onePathEnts_inp _ [] _ leaf hz))
  obtain ⟨D, hD⟩ := finite_choice (α := TShape) (P := fun r a => ∀ hr : r < es.length,
      Interp Δ (teleCtx (recArgTys d j Tj ls) r) (teleEntry (recArgTys d j Tj ls) r)
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))
        (Valuation.ofList ((es.take r).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) r).subst
        (Subst.dflt.consList ((es.take r).map (·.1.subst σ)))) (es[r].1.subst σ) es[r].2)
    es.length fun r hr => by
      obtain ⟨a, ha⟩ := hdom r hr; exact ⟨a, fun _ => ha⟩
  have hstage {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (recArgTys d j Tj ls) []
      (es.map fun p => (p.1.subst σ, p.2)) leaf).take pre.length) :
      pathStage pre = Subst.dflt.consList ((es.take pre.length).map (·.1.subst σ)) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathStage, List.map_take, hEtm, ← List.map_take]
  have hval {pre : List (Entry TShape)} (h1 : pre = (onePathEnts (recArgTys d j Tj ls) []
      (es.map fun p => (p.1.subst σ, p.2)) leaf).take pre.length) (i : Nat) :
      (Valuation.ofList ((es.take pre.length).map (·.2)) i).LE Δ (pathVal pre i) := by
    generalize pre.length = r at h1 ⊢
    subst h1
    rw [pathVal, List.map_take, List.map_take]
    exact Valuation.ofList_le (Forall₂.take' r hEinp) i
  have hfull {path es'} (hf : (onePath (recArgTys d j Tj ls) []
      (es.map fun p => (p.1.subst σ, p.2)) leaf).follow path = some es')
      (hl : es'.length = (recArgTys d j Tj ls).length) :
      es' = onePathEnts (recArgTys d j Tj ls) [] (es.map fun p => (p.1.subst σ, p.2)) leaf := by
    have hp := onePath_follow_prefix hf (Nat.le_of_eq (by rw [hl, hEl, hel]))
    rwa [List.take_of_length_le (Nat.le_of_eq (by rw [hl, hEl, hel]))] at hp
  have hne : recArgTys d j Tj ls ≠ [] := by
    intro h; have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls); rw [h] at this; simp at this
  have D' : RecData Δ rn d j Tj ls
      (onePath (recArgTys d j Tj ls) [] (es.map fun p => (p.1.subst σ, p.2)) leaf)
      (fun path => D (path.length - 1)) (fun _ => dc) (fun _ => q) (fun _ => c) (fun _ => fs) := by
    refine ⟨hcT, hw, fun path pre e hf hl => ?_, fun path pre e hf hl => ?_,
      fun path es' hf hl => ?_, fun path es' hf hl => ?_, fun path es' hf hl => ?_,
      fun path es' hf hl => ?_⟩
    · obtain ⟨h1, -, hp⟩ := onePath_follow_snoc' hf (by rw [hEl, hel]; exact hl)
      rw [hp, Nat.add_sub_cancel, hstage h1]
      exact ((hD pre.length (by rw [hel]; omega)) (by rw [hel]; omega)).1.mono_val hΔ
        fun i _ _ => hval h1 i
    · obtain ⟨h1, h2, hp⟩ := onePath_follow_snoc' hf (by rw [hEl, hel]; exact hl)
      rw [hp, Nat.add_sub_cancel, hstage h1]
      obtain ⟨-, hty, hsl⟩ := (hD pre.length (by rw [hel]; omega)) (by rw [hel]; omega)
      obtain ⟨htm, k, hk, hinp⟩ := hEr pre.length (by rw [hEl, hel]; exact hl)
        (by rw [hel]; exact hl)
      rw [h2, htm, hinp]
      exact ⟨hty, hsl.1.lift_subject hΔ (Nat.le_trans (hgl _ (List.getElem_mem _)).2 hk), hsl.2⟩
    · rw [hfull hf hl, hEtm]; exact hwit _ hEL
    · rw [hfull hf hl, hEtm, onePathEnts_last _ _ _ _ hz hne]; exact hleaf _ hEL
    · rw [hfull hf hl, pathStage, pathVal, hEtm]; exact hcod _ hEL
    · rw [hfull hf hl, pathStage, hEtm, onePathEnts_last _ _ _ _ hz hne]; exact hcs
  have hconst := D'.interp (Γ := Γ) (σ := σ) (ρ := ρ) hr hδ hi hls hlen (.refl hw)
  have := onePath_interp' hTs hΔ W hlw hlnb (recArgTys d j Tj ls) [] [] es rfl hel rfl
    (by simpa using hargs) hg (by simpa using hconst)
  simpa using this

/-! ## Moving an interpretation between two lifts of a term -/

/-- Two lifts of a term typed in `Ψ`, at stages and valuations that agree along the lifts. -/
theorem Interp.relift {Δ Ψ Γ₁ Γ₂ : List VExpr} (hΔ : ⊢ Δ) (hΨ : ⊢ Ψ) {t T : VExpr}
    (ht : Ψ ⊢ t : T) {l₁ l₂ : Lift} (W₁ : Ctx.Lift' l₁ Ψ Γ₁) (W₂ : Ctx.Lift' l₂ Ψ Γ₂)
    {σ₁ σ₂ : Subst} {ρ₁ ρ₂ : Valuation} (hS : SubstEq Δ σ₁ σ₁ Γ₁)
    (hσ : ∀ i < Ψ.length, σ₁ (l₁.liftVar i) = σ₂ (l₂.liftVar i))
    (hρ : ∀ i < Ψ.length, (ρ₁ (l₁.liftVar i)).LE Δ (ρ₂ (l₂.liftVar i))) {m : TShape}
    (H : Interp Δ Γ₁ (t.lift' l₁) σ₁ ρ₁ m) : Interp Δ Γ₂ (t.lift' l₂) σ₂ ρ₂ m := by
  have h1 := H.unweak hΔ hΨ ht W₁ hS (ρ := fun i => ρ₁ (l₁.liftVar i)) (fun _ => rfl)
  have W : SubstEq Δ (σ₁.lift_l l₁) (σ₂.lift_l l₂) Ψ :=
    (hS.lift_l W₁ hΨ).congr_right fun i hi => hσ i hi
  have h2 := (h1.stage hΔ hΨ ht W).mono_val hΔ (ρ' := fun i => ρ₂ (l₂.liftVar i))
    fun i _ hlk => hρ i hlk.lt
  exact h2.weak' hΨ W₂ (fun _ => rfl)

theorem subst_relift {Ψ : List VExpr} (hΨ : ⊢ Ψ) {t T : VExpr} (ht : Ψ ⊢ t : T) {l₁ l₂ : Lift}
    {σ₁ σ₂ : Subst} (hσ : ∀ i < Ψ.length, σ₁ (l₁.liftVar i) = σ₂ (l₂.liftVar i)) :
    (t.lift' l₁).subst σ₁ = (t.lift' l₂).subst σ₂ := by
  rw [subst_lift', subst_lift']
  exact (closedN_of_typed hΨ ht).subst_congr fun i hi => hσ i hi

/-- A λ-shape named at an approximant of a Π-type is labelled by the domain. -/
theorem named_lam_label {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {D B : VExpr} {σ ρ} {P : TShape}
    (hP : Interp Δ Γ (.forallE D B) σ ρ P) {nG : Nat} {AG : VExpr} {gG : ShapeFun nG}
    (hG : P.Named Δ (Shape.T (n := nG+1) (.lam AG gG))) : TyEq Δ AG (D.subst σ) := by
  cases hG with
  | base hnb hty _ => cases hty with | lam => exact absurd trivial hnb
  | ind hty => cases hty
  | pi hty =>
  cases hty with
  | lam _ _ _ _ _ _ _ _ hlabG =>
  cases hP with
  | forallE _ _ hwfc _ _ hlePi =>
  exact hlabG.trans (hlePi.forallE_decomp hΔ hwfc (.refl hwfc.2.2.2.1)).1.1

/-- A lookup in a λ-shape named at an approximant of a Π into a sort is a type. -/
theorem lookup_sort_typed {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {D : VExpr} {v : VLevel} {σ ρ}
    {P : TShape} (hP : Interp Δ Γ (.forallE D (.sort v)) σ ρ P) {nG : Nat} {AG : VExpr}
    {gG : ShapeFun nG} (hG : P.Named Δ (Shape.T (n := nG+1) (.lam AG gG))) {A tm : VExpr}
    {x c : TShape} (h : TEvaluates Δ gG A tm x c) : c.HasType Δ .type := by
  cases hG with
  | base hnb hty _ => cases hty with | lam => exact absurd trivial hnb
  | ind hty => cases hty
  | @pi _ nP A' B' dP fP _ cs hty hent hin hevc hout
  cases hP with | @forallE _ _ _ _ nc gc dc _ _ hAint hdty hwfc _ hbodyc hlePi
  obtain ⟨hPiLab, _, hcovc⟩ := hlePi.forallE_decomp hΔ hwfc (.refl hwfc.2.2.2.1)
  have hgc : ∀ e ∈ gc, e.out.T.LE Δ (TShape.sort (Univ.mk v)) := fun e he =>
    (hbodyc e he).le_sort
  have hfP : ∀ e ∈ fP, e.out.T.LE Δ (TShape.sort (Univ.mk v)) := fun e he =>
    TEvaluates.le_of hΔ hgc (hcovc e he)
  have hG : ∀ e ∈ gG, e.out.T.HasType Δ .type := by
    intro e he
    obtain ⟨pc, hpc, hpceq⟩ : ∃ pc ∈ cs, pc.1 = ⟨e.tm, e.inp.T, e.out.T⟩ := by
      have : (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape) ∈
          (Shape.T (n := nG+1) (ShapeS.lam AG gG)).entries :=
        List.mem_map_of_mem (f := fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) he
      rw [hent, List.mem_map] at this
      obtain ⟨pc, hpc, heq⟩ := this
      exact ⟨pc, hpc, heq⟩
    have hcode := hevc pc hpc
    have hnm := hout pc hpc
    rw [hpceq] at hnm
    have hle2 := TEvaluates.le_of hΔ hfP hcode
    rcases TShape.le_sort_cases hle2 with hb | hs
    · have hb' : e.out.T.2 = .bot := hnm.hasType.bot_r hΔ hb
      show TShape.HasType Δ ⟨e.out.T.1, e.out.T.2⟩ _
      rw [hb']; exact .bot (.sort rfl)
    · exact hnm.hasType.cumul hs (Bool.le_true' _)
  exact TEvaluates.tHasType hΔ (c := TShape.type) rfl hG h

/-! ## The iota rule's indices -/

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

/-- The constructor's indices in the iota rule's left side. -/
def idxArgs (d : VInductDecl) (c : VConstructor) (ls : List VLevel) : List VExpr :=
  (c.indices.map fun e => (e.instL d.recLevels).reseat
    (d.allTypes.length + d.allCtors.length) c.fields.length c.fields.length 0 0).map (·.instL ls)

/-- The major premise's type over the type former's own telescope. -/
def majBase (d : VInductDecl) (Tj : VInductiveType) (ls : List VLevel) : VExpr :=
  .appN (.const Tj.name (d.recLevels.map (·.inst ls)))
    (bvars (d.params.length + Tj.indices.length) 0)

@[simp] theorem length_idxArgs : (idxArgs d c ls).length = c.indices.length := by
  simp [idxArgs]

theorem iotaArgs_eq :
    (iotaArgs d c).map (·.instL ls) = bvars (recNB d) c.fields.length ++ idxArgs d c ls ++
      [.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)] := by
  rw [iotaArgs_split]; rfl

theorem iotaTy_eq :
    (iotaTy d j c).instL ls =
      .app (.appN (.bvar (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j)))
        (idxArgs d c ls))
        (.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)) := by
  simp [iotaTy, idxArgs, VExpr.instL, instL_appN, instL_bvars, iotaCtorArgs]

theorem bvars_liftN_lo (n a k : Nat) (h : n ≤ k) : (bvars n 0).map (·.liftN a k) = bvars n 0 := by
  simp only [bvars, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  simp only [Function.comp_apply, liftN, liftVar, Nat.add_zero, ite_eq_left (show i < k by omega)]

theorem majBase_liftN (a : Nat) :
    (majBase d Tj ls).liftN a Tj.indices.length = .appN (.const Tj.name (d.recLevels.map (·.inst ls)))
      (bvars d.params.length (Tj.indices.length + a) ++ bvars Tj.indices.length 0) := by
  simp only [majBase, liftN_appN, liftN]
  rw [← VExpr.bvars_append, List.map_append]
  simp only [Nat.add_zero]
  rw [bvars_liftN_hi _ _ _ _ (Nat.le_refl _), bvars_liftN_lo _ _ _ (Nat.le_refl _)]

theorem recArgTys_split (hnest : Tj.nested = none) :
    recArgTys d j Tj ls = (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) ++
      liftTele (d.allTypes.length + d.allCtors.length)
        (Tj.indices.map (·.instL (d.recLevels.map (·.inst ls)))) ++
      [(majBase d Tj ls).liftN (d.allTypes.length + d.allCtors.length) Tj.indices.length] := by
  rw [recArgTys_eq, majBase_liftN, VInductiveType.typeApp_of_none hnest]
  simp [instL_appN, VExpr.instL, instL_bvars, instL_liftTele, List.map_map, Function.comp_def,
    instL_instL, Nat.add_comm]


theorem liftTele_liftTele (a b : Nat) : ∀ (As : List VExpr) (k : Nat),
    liftTele a (liftTele b As k) k = liftTele (b + a) As k
  | [], _ => rfl
  | A :: As, k => by
    simp only [liftTele, liftTele_liftTele a b As (k + 1)]
    rw [liftN'_liftN' (Nat.le_refl _) (Nat.le_add_left _ _)]

/-- The motive's variable in the iota rule's binders: a Π over the type's indices and its
application into a sort. -/
theorem motive_lookup (hnest : Tj.nested = none) (hTj : d.allTypes[j]? = some Tj) :
    Lookup ((iotaCtx d c).map (·.instL ls)).reverse
      (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j))
      (.foralls (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (Tj.indices.map (·.instL (d.recLevels.map (·.inst ls)))))
        (.forallE ((majBase d Tj ls).liftN (d.allTypes.length + d.allCtors.length +
          c.fields.length) Tj.indices.length) (.sort (d.motiveLevel.inst ls)))) := by
  have hj : j < d.allTypes.length := (List.getElem?_eq_some_iff.1 hTj).1
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hAl : ((iotaCtx d c).map (·.instL ls)).length = recNB d + c.fields.length := by
    simp [iotaCtx, hB]
  have hi : d.params.length + j < ((iotaCtx d c).map (·.instL ls)).length := by
    rw [hAl]; simp [recNB]; omega
  have hlk := Lookup.reverse_append ((iotaCtx d c).map (·.instL ls)) (Γ := []) _ hi
  rw [List.append_nil] at hlk
  obtain ⟨hm, hmot⟩ := VInductDecl.getElem_motiveTypes (d := d) (ls := d.recLevels)
    (v := d.motiveLevel) hTj
  have e1 : ((iotaCtx d c).map (·.instL ls))[d.params.length + j]'hi =
      (d.motiveType d.recLevels d.motiveLevel j Tj).instL ls := by
    rw [List.getElem_map]
    unfold iotaCtx VInductDecl.recBinders
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp), ← hmot]
    simp
  rw [e1, hAl, show recNB d + c.fields.length - 1 - (d.params.length + j) =
      c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j) by simp [recNB]; omega,
    show recNB d + c.fields.length - (d.params.length + j) =
      d.allTypes.length + d.allCtors.length + c.fields.length - j by simp [recNB]; omega] at hlk
  refine (congrArg _ ?_).mp hlk
  have eL : j + (d.allTypes.length + d.allCtors.length + c.fields.length - j) =
      d.allTypes.length + d.allCtors.length + c.fields.length := by omega
  simp only [VInductDecl.motiveType, VInductiveType.typeApp_of_none hnest, instL_foralls',
    instL_liftTele, List.map_map, Function.comp_def, instL_instL, liftN_foralls,
    liftTele_liftTele, VExpr.instL, instL_appN, VExpr.length_liftTele, List.length_map, eL,
    Nat.zero_add, liftN_appN, liftN, List.map_append, instL_bvars]
  rw [majBase_liftN, bvars_liftN_hi _ _ _ _ (Nat.le_add_left _ _),
    bvars_liftN_lo _ _ _ (Nat.le_refl _)]
  congr 4
  rw [show j + Tj.indices.length + (d.allTypes.length + d.allCtors.length + c.fields.length - j) =
    Tj.indices.length + (d.allTypes.length + d.allCtors.length + c.fields.length) by omega]


theorem liftTele_take (n : Nat) : ∀ (As : List VExpr) (k i : Nat),
    (liftTele n As k).take i = liftTele n (As.take i) k
  | [], _, _ => by simp [liftTele]
  | _ :: _, _, 0 => by simp [liftTele]
  | A :: As, k, i + 1 => by simp [liftTele, liftTele_take n As (k + 1) i]

theorem iotaCtx_lift_params :
    Ctx.Lift' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length))
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse
      ((iotaCtx d c).map (·.instL ls)).reverse := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hP := recBinders_take_params' (d := d) (ls := ls)
  generalize hBB : (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) = BB at hP
  have hBl : BB.length = recNB d := by rw [← hBB]; simp [hB]
  have e : ((iotaCtx d c).map (·.instL ls)).reverse =
      ((liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))))).reverse ++
        (BB.drop d.params.length).reverse) ++ (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse := by
    rw [iotaCtx_instL, hBB, ← hP, List.append_assoc, ← List.reverse_append, ← List.reverse_append,
      List.take_append_drop]
  rw [e]
  have := Ctx.Lift'.skipN_append (Ctx.Lift'.refl (Γ := (d.params.map
    (·.instL (d.recLevels.map (·.inst ls)))).reverse))
    ((liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))))).reverse ++
        (BB.drop d.params.length).reverse)
  rwa [show ((liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))))).reverse ++
        (BB.drop d.params.length).reverse).length =
      d.allTypes.length + d.allCtors.length + c.fields.length by
    simp [hBl, recNB]; omega] at this

theorem recBinders_lift_params :
    Ctx.Lift' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length))
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse
      ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).reverse := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hP := recBinders_take_params' (d := d) (ls := ls)
  generalize hBB : (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) = BB at hP
  have hBl : BB.length = recNB d := by rw [← hBB]; simp [hB]
  have e : BB.reverse = (BB.drop d.params.length).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse := by
    rw [← hP, ← List.reverse_append, List.take_append_drop]
  rw [e]
  have := Ctx.Lift'.skipN_append (Ctx.Lift'.refl (Γ := (d.params.map
    (·.instL (d.recLevels.map (·.inst ls)))).reverse)) (BB.drop d.params.length).reverse
  rwa [show (BB.drop d.params.length).reverse.length = d.allTypes.length + d.allCtors.length by
    simp [hBl, recNB]; omega] at this

theorem lift_tele_prefix {N : Nat} {Ps Is Γ : List VExpr}
    (W : Ctx.Lift' (Lift.skipN .refl N) Ps.reverse Γ) {i : Nat} (hi : i ≤ Is.length) :
    Ctx.Lift' (Lift.consN (Lift.skipN .refl N) i) ((Is.take i).reverse ++ Ps.reverse)
      (((liftTele N Is).take i).reverse ++ Γ) := by
  have := Ctx.Lift'.consN_tele (Is.take i) W
  rw [List.length_take, Nat.min_eq_left hi] at this
  rw [liftTele_take, liftTele_eq_liftTele']
  exact this

theorem getElem_liftTele_lift' {N : Nat} {Is : List VExpr} {i : Nat} (hi : i < Is.length) :
    (liftTele N Is)[i]'(by simpa using hi) = Is[i].lift' (Lift.consN (Lift.skipN .refl N) i) := by
  rw [VExpr.getElem_liftTele, lift'_consN_skipN, Nat.zero_add]


theorem subst_bvars_cons {τ : Subst} {a : VExpr} (n j : Nat) :
    (bvars n (j + 1)).map (·.subst (τ.cons a)) = (bvars n j).map (·.subst τ) := by
  simp only [bvars, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, VExpr.subst, ← Nat.add_assoc]
  rfl

theorem recCod_subst_args (hlen : c.indices.length = Tj.indices.length)
    (hj : j < d.allTypes.length) {σ : Subst} :
    (recCod d j Tj).subst
      (Subst.dflt.consList ((((iotaArgs d c).map (·.instL ls))).map (·.subst σ))) =
      ((iotaTy d j c).instL ls).subst σ := by
  rw [iotaArgs_eq, iotaTy_eq, List.map_append, List.map_append, List.map_singleton,
    Subst.consList_concat]
  simp only [recCod, VExpr.subst, subst_appN]
  congr 2
  · rw [show 1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j) =
      (Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)) + 1 by omega]
    show Subst.dflt.consList _ (Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)) = _
    rw [Subst.consList_append, show Tj.indices.length + d.allCtors.length +
        (d.allTypes.length - 1 - j) = (d.allCtors.length + (d.allTypes.length - 1 - j)) +
          ((idxArgs d c ls).map (·.subst σ)).length by simp [hlen]; omega,
      Subst.consList_ge, consList_bvars_map' (by simp [recNB]; omega)]
    congr 1; omega
  · rw [subst_bvars_cons, Subst.consList_append, show Tj.indices.length =
        ((idxArgs d c ls).map (·.subst σ)).length by simp [hlen], subst_bvars_consList]

end

/-- **The iota rule, under its binders, at a typed stage.** -/
theorem RecSpec.iota_defeq_at {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) {q : Nat}
    {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) (hlenI : c.indices.length = Tj.indices.length)
    (hj : j < d.allTypes.length) {Δ : List VExpr} {σ : Subst}
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ ((iotaCtx d c).map (·.instL ls)).reverse) :
    Δ ⊢ ((iotaBody d q c).instL ls).subst σ ≡
      (VExpr.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))).subst σ :
      ((iotaTy d j c).instL ls).subst σ := by
  have hdf := hr.1.iota hq
  rw [hr.iotaRule_eq] at hdf
  have hext0 : [] ⊢ (VExpr.lams (iotaCtx d c) (.appN (.const rn (VLevel.params d.recUVars))
      (iotaArgs d c))).instL ls ≡ (VExpr.lams (iotaCtx d c) (iotaBody d q c)).instL ls :
      (VExpr.foralls (iotaCtx d c) (iotaTy d j c)).instL ls :=
    VEnv.IsDefEq.extra hdf hls hlen
  simp only [instL_lams, instL_foralls, instL_appN, VExpr.instL, VLevel.inst_map_id hlen]
    at hext0
  generalize hBs : (iotaCtx d c).map (·.instL ls) = Bs at hext0 W
  have hcl := VEnv.IsDefEq.closedN henv hext0 trivial
  have hcl' := VEnv.IsDefEq.closedN henv hext0.symm trivial
  obtain ⟨_, hTy0⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial hext0
  have hclT := VEnv.IsDefEq.closedN henv hTy0 trivial
  have hNm : Bs.length = recNB d + c.fields.length := by
    rw [← hBs]; simp [iotaCtx, length_recBinders]
  let as := (bvars Bs.length 0).map (·.subst σ)
  let τ0 : Subst := fun i => σ (i + Bs.length)
  have hτ : τ0.consList as = σ := by
    funext i
    by_cases hi : i < Bs.length
    · rw [Subst.consList_lt _ _ _ (by simp [as]; exact hi)]
      simp [as, bvars, List.getElem_map, List.getElem_range, ← List.map_reverse, VExpr.subst]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + Bs.length := ⟨i - Bs.length, by omega⟩
      have := Subst.consList_ge τ0 as k
      simp only [as, List.length_map, length_bvars] at this
      rw [this]
  have hlen' : as.length = Bs.length := by simp [as]
  have hTele : LModel.env.IsTele LModel.U [] Bs := by
    rw [← hBs]; simpa using (isTele_of_onCtx (hr.1.ctx hq)).instL hls
  have W' : SubstEq Δ (τ0.consList as) (τ0.consList as) (Bs.reverse ++ []) := by
    rw [hτ, List.append_nil]; exact W
  have hbody : (Bs.reverse ++ []) ⊢ (iotaBody d q c).instL ls : (iotaTy d j c).instL ls := by
    rw [List.append_nil, ← hBs]
    have := (hr.1.bodyTy hq).instL hls
    rwa [List.map_reverse] at this
  have hargs := hr.1.args hq hls hlen
  rw [hBs] at hargs
  have hlhs : (Bs.reverse ++ []) ⊢ .appN (.const rn ls) ((iotaArgs d c).map (·.instL ls)) :
      (iotaTy d j c).instL ls := by
    rw [List.append_nil]
    have := hr.app_typed hls hlen hargs
    have e := recCod_subst_args (d := d) (j := j) (Tj := Tj) (c := c) (ls := ls) hlenI hj
      (σ := Subst.id)
    simp only [subst_id, List.map_id'] at e
    rwa [e] at this
  have hR := VEnv.IsDefEq.lams_beta henv hΔ (Δ := []) (τ := τ0) .nil hTele hbody hlen' W'
  have hL := VEnv.IsDefEq.lams_beta henv hΔ (Δ := []) (τ := τ0) .nil hTele hlhs hlen' W'
  rw [hcl.subst_eq Subst.Fixes.zero, hτ] at hL
  rw [hcl'.subst_eq Subst.Fixes.zero, hτ] at hR
  have hX : Δ ⊢ VExpr.lams Bs (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))) ≡
      .lams Bs ((iotaBody d q c).instL ls) :
      (VExpr.foralls Bs ((iotaTy d j c).instL ls)).subst τ0 := by
    rw [hclT.subst_eq Subst.Fixes.zero]; exact hext0.weak0 henv
  have hA := VEnv.IsDefEq.appN_substT (Δ := []) hX hlen' W'
  rw [hτ] at hA
  exact hR.symm.trans (hA.symm.trans hL)

/-! ## Positions -/

theorem consList_lt' (τ : Subst) {L : List VExpr} {i : Nat} (hi : i < L.length) :
    τ.consList L i = L[L.length - 1 - i] := by
  rw [Subst.consList_lt _ _ _ hi, List.getElem_reverse]

theorem consList_ge' (τ : Subst) (L : List VExpr) {i : Nat} (hi : L.length ≤ i) :
    τ.consList L i = τ (i - L.length) := by
  have := Subst.consList_ge τ L (i - L.length)
  rwa [Nat.sub_add_cancel hi] at this

theorem Valuation.pushList_ge : ∀ (ρ : Valuation) (L : List TShape) (i : Nat),
    ρ.pushList L (i + L.length) = ρ i
  | _, [], _ => rfl
  | ρ, x :: L, i => by
    show (ρ.push x).pushList L (i + (L.length + 1)) = _
    rw [show i + (L.length + 1) = (i + 1) + L.length by omega, Valuation.pushList_ge (ρ.push x) L]
    rfl

theorem Valuation.pushList_lt : ∀ (ρ : Valuation) (L : List TShape) {i : Nat}
    (hi : i < L.length), ρ.pushList L i = L[L.length - 1 - i]
  | _, [], _, h => nomatch h
  | ρ, x :: L, i, hi => by
    show (ρ.push x).pushList L i = _
    by_cases h : i < L.length
    · rw [Valuation.pushList_lt (ρ.push x) L h]
      have e : (x :: L).length - 1 - i = (L.length - 1 - i) + 1 := by simp; omega
      simp only [e, List.getElem_cons_succ]
    · have hiL : i = L.length := by simp at hi; omega
      subst hiL
      have := Valuation.pushList_ge (ρ.push x) L 0
      rw [Nat.zero_add] at this
      rw [this]
      simp [Valuation.push]

theorem Valuation.ofList_lt (L : List TShape) {i : Nat} (hi : i < L.length) :
    Valuation.ofList L i = L[L.length - 1 - i] := by
  simp only [Valuation.ofList]
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_reverse]

theorem foralls_tele {Γ Ds : List VExpr} {B : VExpr} (hΓ : ⊢ Γ) {u : VLevel}
    (h : Γ ⊢ .foralls Ds B : .sort u) :
    ⊢ (Ds.reverse ++ Γ) ∧ ∃ v, Ds.reverse ++ Γ ⊢ B : .sort v := by
  obtain ⟨h1, h2⟩ := VEnv.IsType.foralls_inv henv ⟨u, h⟩
  exact ⟨h1.onCtx hΓ, h2⟩


section
variable {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {Δ : List VExpr} {σ : Subst}
  {ρ : Valuation} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ)
  (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
    TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
include hAdm hBty

/-- The recursor's binder arguments in the iota rule have their slots as typed inputs. -/
theorem iota_rec_dom {g : VExpr → TShape} (hg : ∀ v, g (.bvar v) = ρ v) {j : Nat} {Tj : VInductiveType}
    (hnest : Tj.nested = none) (hTs : ⊢ (recArgTys d j Tj ls).reverse) {args : List VExpr}
    (hargs : (iotaArgs d c).map (·.instL ls) = args)
    (hL : args.length = (recArgTys d j Tj ls).length)
    (r : Nat) (hr : r < recNB d) (hr' : r < args.length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) r) (teleEntry (recArgTys d j Tj ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))
        (Valuation.ofList ((args.take r).map (g))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ))))
        (args[r].subst σ) (g args[r]) := by
  subst hargs
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hrT : r < (recArgTys d j Tj ls).length := Nat.lt_trans hr recNB_le
  have WΨ := iotaCtx_lift_prefix (d := d) (c := c) (ls := ls) (r := r) hr
  have e : teleCtx (recArgTys d j Tj ls) (r + 1) =
      (((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).take (r + 1)).reverse := by
    unfold teleCtx
    rw [recArgTys_split hnest, List.append_assoc, List.take_append_of_le_length (by simp; omega)]
  rw [← e] at WΨ
  refine dom_of_lift hAdm hTs hL hrT WΨ (fun i hi => ?_) hBty hg
  rw [iotaArgs_eq, List.append_assoc, List.getElem?_append_left (by simp; omega), bvars_getElem? (by omega),
    Lift.liftVar_skipN]
  simp only [Lift.liftVar, Option.some.injEq, VExpr.bvar.injEq]; omega


end

section
variable {d : VInductDecl} {c : VConstructor} {ls : List VLevel}

theorem consList_take_map_eq (τ : Subst) {L : List VExpr} {f : VExpr → VExpr} {r v : Nat}
    (hr : r ≤ L.length) (hv : v < r) {a : VExpr} (ha : L[r - 1 - v]? = some a) :
    τ.consList ((L.take r).map f) v = f a := by
  rw [consList_lt' _ (by simp; omega), List.getElem_eq_iff]
  simp only [List.length_map, List.length_take, Nat.min_eq_left hr, List.getElem?_map,
    List.getElem?_take, show r - 1 - v < r by omega, ite_true, ha, Option.map_some]

theorem args_getElem?_idx {r : Nat} (hr : r < c.indices.length) :
    ((iotaArgs d c).map (·.instL ls))[recNB d + r]? = (idxArgs d c ls)[r]? := by
  rw [iotaArgs_eq, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp

theorem args_getElem?_bv {r : Nat} (hr : r < recNB d) :
    ((iotaArgs d c).map (·.instL ls))[r]? = some (.bvar (recNB d - 1 - r + c.fields.length)) := by
  rw [iotaArgs_eq, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega), bvars_getElem? hr]

theorem length_iotaArgs' :
    ((iotaArgs d c).map (·.instL ls)).length = recNB d + c.indices.length + 1 := by
  rw [iotaArgs_eq]; simp; omega

/-- The two stages the `i`th index's type is read at agree along the two lifts of its context. -/
theorem stage_agree {σ : Subst} {i : Nat} (hi : i ≤ c.indices.length) :
    ∀ v < d.params.length + i,
      (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
        ((Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
          c.fields.length)) i).liftVar v) =
      (Subst.dflt.consList ((((iotaArgs d c).map (·.instL ls)).take (recNB d + i)).map
        (·.subst σ))) ((Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length))
          i).liftVar v) := by
  intro v hv
  have hA := length_iotaArgs' (d := d) (c := c) (ls := ls)
  rw [Lift.liftVar_consN_skipN, Lift.liftVar_consN_skipN]
  simp only [liftVar]
  by_cases hvi : v < i
  · rw [ite_eq_left hvi, ite_eq_left hvi]
    obtain ⟨a, ha⟩ : ∃ a, (idxArgs d c ls)[i - 1 - v]? = some a :=
      ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    rw [consList_take_map_eq _ (by simp; omega) hvi ha,
      consList_take_map_eq _ (by omega) (by omega)
        (by rw [show recNB d + i - 1 - v = recNB d + (i - 1 - v) by omega,
          args_getElem?_idx (by omega)]; exact ha)]
  · rw [ite_eq_right hvi, ite_eq_right hvi, consList_ge' _ _ (by simp; omega),
      consList_take_map_eq _ (by omega) (by simp [recNB] at hv ⊢; omega)
        (args_getElem?_bv (by simp [recNB] at hv ⊢; omega))]
    simp only [VExpr.subst, List.length_map, List.length_take, length_idxArgs,
      Nat.min_eq_left hi]
    congr 1; simp [recNB]; omega


/-- The recursor's arguments in the iota rule, with their inputs: the binders' slots, the
indices' lowered inputs, and the major premise's constructor shape. -/
def iotaEs (d : VInductDecl) (c : VConstructor) (ls : List VLevel) (ρ : Valuation)
    (xs : List TShape) (X : TShape) : List (VExpr × TShape) :=
  (bvars (recNB d) c.fields.length).map (fun a => (a, vslot ρ a)) ++ (idxArgs d c ls).zip xs ++
    [(.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c), X)]

theorem iotaEs_fst {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) :
    (iotaEs d c ls ρ xs X).map (·.1) = (iotaArgs d c).map (·.instL ls) := by
  rw [iotaArgs_eq]
  simp [iotaEs, List.map_fst_zip, hxs, Function.comp_def]

theorem iotaEs_snd {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) :
    (iotaEs d c ls ρ xs X).map (·.2) =
      (bvars (recNB d) c.fields.length).map (vslot ρ) ++ xs ++ [X] := by
  simp [iotaEs, List.map_snd_zip, hxs, Function.comp_def]

theorem ofList_take_eq {L : List TShape} {r v : Nat} (hr : r ≤ L.length) (hv : v < r) {x : TShape}
    (hx : L[r - 1 - v]? = some x) : Valuation.ofList (L.take r) v = x := by
  rw [Valuation.ofList_lt _ (by simp; omega), List.getElem_eq_iff]
  simp only [List.length_take, Nat.min_eq_left hr, List.getElem?_take,
    show r - 1 - v < r by omega, ite_true, hx]

/-- The two valuations the `i`th index's type is read at agree along the two lifts. -/
theorem val_agree {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) {i : Nat} (hi : i ≤ c.indices.length) :
    ∀ v < d.params.length + i,
      (ρ.pushList (xs.take i)) ((Lift.consN (Lift.skipN .refl (d.allTypes.length +
        d.allCtors.length + c.fields.length)) i).liftVar v) =
      Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2))
        ((Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i).liftVar v) := by
  intro v hv
  rw [List.map_take, iotaEs_snd hxs, Lift.liftVar_consN_skipN,
    Lift.liftVar_consN_skipN]
  simp only [liftVar]
  have hl : ((bvars (recNB d) c.fields.length).map (vslot ρ) ++ xs ++ [X]).length =
      recNB d + c.indices.length + 1 := by simp [hxs]; omega
  by_cases hvi : v < i
  · rw [ite_eq_left hvi, ite_eq_left hvi, Valuation.pushList_lt _ _ (by simp; omega)]
    obtain ⟨x, hx⟩ : ∃ x, xs[i - 1 - v]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ofList_take_eq (by omega) (by omega) (x := x)]
    · rw [List.getElem_eq_iff]
      simp only [List.length_take, Nat.min_eq_left (show i ≤ xs.length by omega),
        List.getElem?_take, show i - 1 - v < i by omega, ite_true, hx]
    · rw [show recNB d + i - 1 - v = recNB d + (i - 1 - v) by omega,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
      simpa using hx
  · rw [ite_eq_right hvi, ite_eq_right hvi]
    have e := Valuation.pushList_ge ρ (xs.take i)
      (d.allTypes.length + d.allCtors.length + c.fields.length + v - i)
    rw [List.length_take, Nat.min_eq_left (show i ≤ xs.length by omega),
      show d.allTypes.length + d.allCtors.length + c.fields.length + v - i + i =
        d.allTypes.length + d.allCtors.length + c.fields.length + v by omega] at e
    rw [e, ofList_take_eq (by omega) (by simp [recNB] at hv ⊢; omega)
      (x := ρ (d.allTypes.length + d.allCtors.length + c.fields.length + v - i))]
    rw [List.getElem?_append_left (by simp [recNB] at hv ⊢; omega),
      List.getElem?_append_left (by simp [recNB] at hv ⊢; omega), List.getElem?_map,
      bvars_getElem? (by simp [recNB] at hv ⊢; omega)]
    simp only [Option.map_some, vslot, Option.some.injEq]
    congr 1; simp [recNB]; omega

end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

/-- The type's indices at the block's levels at the recursor's. -/
def idxTys (d : VInductDecl) (Tj : VInductiveType) (ls : List VLevel) : List VExpr :=
  Tj.indices.map (·.instL (d.recLevels.map (·.inst ls)))

@[simp] theorem length_idxTys : (idxTys d Tj ls).length = Tj.indices.length := by simp [idxTys]

theorem recArgTys_teleCtx (hnest : Tj.nested = none) {i : Nat} (hi : i ≤ Tj.indices.length) :
    teleCtx (recArgTys d j Tj ls) (recNB d + i) =
      ((liftTele (d.allTypes.length + d.allCtors.length) (idxTys d Tj ls)).take i).reverse ++
      ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).reverse := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  unfold teleCtx
  rw [recArgTys_split hnest, List.append_assoc, List.take_append (i := recNB d + i)]
  simp only [List.length_map, hB, Nat.add_sub_cancel_left, List.take_of_length_le
    (show ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).length ≤ recNB d + i by
      simp [hB])]
  rw [List.take_append_of_le_length (by simp; omega), List.reverse_append]
  rfl

theorem recArgTys_teleEntry (hnest : Tj.nested = none) {i : Nat} (hi : i < Tj.indices.length) :
    teleEntry (recArgTys d j Tj ls) (recNB d + i) =
      ((idxTys d Tj ls)[i]'(by simpa using hi)).lift'
        (Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i) := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  unfold teleEntry
  rw [recArgTys_split hnest, List.append_assoc, List.getElem?_append_right (by simp [hB]),
    List.getElem?_append_left (by simp [hB]; omega)]
  simp only [List.length_map, hB, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  exact getElem_liftTele_lift' (Is := idxTys d Tj ls) (by simpa using hi)

theorem recArgTys_teleEntry_major (hnest : Tj.nested = none) :
    teleEntry (recArgTys d j Tj ls) (recNB d + Tj.indices.length) =
      (majBase d Tj ls).lift'
        (Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) Tj.indices.length) := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  unfold teleEntry
  rw [recArgTys_split hnest, List.getElem?_append_right (by simp [hB])]
  simp [hB, lift'_consN_skipN]


theorem iotaEs_getElem_idx {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) {i : Nat} (hi : i < c.indices.length)
    (he : recNB d + i < (iotaEs d c ls ρ xs X).length) :
    (iotaEs d c ls ρ xs X)[recNB d + i] =
      ((idxArgs d c ls)[i]'(by simpa using hi), xs[i]'(by omega)) := by
  rw [List.getElem_eq_iff]
  simp only [iotaEs]
  rw [List.getElem?_append_left (by simp [hxs]; omega), List.getElem?_append_right (by simp)]
  simp [hxs, hi]

theorem iotaEs_take_fst {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) {σ : Subst} (r : Nat) :
    ((iotaEs d c ls ρ xs X).take r).map (·.1.subst σ) =
      (((iotaArgs d c).map (·.instL ls)).take r).map (·.subst σ) := by
  rw [← iotaEs_fst (ls := ls) (ρ := ρ) (X := X) hxs]
  simp [List.map_take, List.map_map, Function.comp_def]

/-- An index type over the type former's telescope before it. -/
theorem idxTy_typed {rn} (hr : RecSpec rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) {i : Nat}
    (hiT : i < Tj.indices.length) :
    ⊢ (((idxTys d Tj ls).take i).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse) ∧
    ∃ u, ((idxTys d Tj ls).take i).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse ⊢
      (idxTys d Tj ls)[i]'(by simpa using hiT) : .sort u := by
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hArg : indArgTys d Tj (d.recLevels.map (·.inst ls)) =
      (d.params.map (·.instL (d.recLevels.map (·.inst ls))) ++ (idxTys d Tj ls).take i) ++
        (idxTys d Tj ls)[i]'(by simpa using hiT) :: (idxTys d Tj ls).drop (i + 1) := by
    simp only [indArgTys, List.map_append, List.append_assoc]
    congr 1
    show idxTys d Tj ls = _
    have h2 := List.take_append_drop i (idxTys d Tj ls)
    rw [List.drop_eq_getElem_cons (by simpa using hiT)] at h2
    exact h2.symm
  have htele := hr.1.ind.argTele hlsR
  rw [hArg] at htele
  obtain ⟨u, hIs⟩ := tele_entry htele
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at htele
  refine ⟨(onCtx_append_right htele).1, u, ?_⟩
  rwa [List.reverse_append] at hIs

/-- **An index's lowered input is typed at the recursor's index entry**, the code it is named at
being read in the motive's telescope and moved to the recursor's. -/
theorem iota_idx_dom {rn} (hr : RecSpec rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    (hq : d.allCtors[q]? = some (j, c)) {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst} {ρ : Valuation}
    {xs : List TShape} (hxs : xs.length = c.indices.length) {X : TShape} {i : Nat}
    (hi : i < c.indices.length)
    (hS : SubstEq Δ (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
      (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
      (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse))
    (hwv : (ρ.pushList (xs.take i)).WF Δ
      (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse))
    (hD : i < (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
      (idxTys d Tj ls)).length) {a : TShape}
    (hI : Interp Δ (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse)
      (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length) (idxTys d Tj ls))[i]
      (σ.consList (((idxArgs d c ls).take i).map (·.subst σ))) (ρ.pushList (xs.take i)) a)
    (hty : a.HasType Δ .type)
    (hsl : a.Slot Δ (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls))[i]).subst (σ.consList (((idxArgs d c ls).take i).map (·.subst σ))))
      (((idxArgs d c ls)[i]'(by simpa using hi)).subst σ) (xs[i]'(by omega)))
    (he : recNB d + i < (iotaEs d c ls ρ xs X).length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) (recNB d + i))
        (teleEntry (recArgTys d j Tj ls) (recNB d + i))
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
        (Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ))))
        ((iotaEs d c ls ρ xs X)[recNB d + i].1.subst σ) (iotaEs d c ls ρ xs X)[recNB d + i].2 := by
  have hc := hr.1.ctors hq
  have hlenI : c.indices.length = Tj.indices.length := hc.1.indLen
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hiT : i < Tj.indices.length := hlenI ▸ hi
  obtain ⟨hΨ, u, hIs⟩ := idxTy_typed hr hls hiT
  have hlΨ : (((idxTys d Tj ls).take i).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse).length = d.params.length + i := by
    simp [length_idxTys]; omega
  have W₁ := lift_tele_prefix (Is := idxTys d Tj ls) (iotaCtx_lift_params (d := d) (c := c) (ls := ls))
    (i := i) (by simp; omega)
  have W₂ := lift_tele_prefix (Is := idxTys d Tj ls) (recBinders_lift_params (d := d) (ls := ls))
    (i := i) (by simp; omega)
  rw [← recArgTys_teleCtx hr.1.nested (by omega)] at W₂
  have hσ := stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (Nat.le_of_lt hi)
  have hρ := val_agree (d := d) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs (Nat.le_of_lt hi)
  rw [getElem_liftTele_lift' (by simpa using hiT)] at hI hsl
  have hI' := Interp.relift hΔ hΨ hIs W₁ W₂ hS
    (σ₂ := Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
    (ρ₂ := Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2)))
    (fun v hv => by rw [hlΨ] at hv; rw [iotaEs_take_fst hxs]; exact hσ v hv)
    (fun v hv => by
      rw [hlΨ] at hv; rw [← hρ v hv]
      obtain ⟨_, hlk⟩ := exists_lookup (Γ := ((idxTys d Tj ls).take i).reverse ++
        (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse) (i := v) (by rw [hlΨ]; exact hv)
      exact .refl (hwv (hlk.weak' W₁)))
    hI
  refine ⟨a, ?_, hty, ?_⟩
  · rw [recArgTys_teleEntry hr.1.nested hiT]; exact hI'
  · have hEq := subst_relift hΨ hIs (l₁ := Lift.consN (Lift.skipN .refl
        (d.allTypes.length + d.allCtors.length + c.fields.length)) i)
      (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i)
      (σ₁ := σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
      (σ₂ := Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
      (fun v hv => by rw [hlΨ] at hv; rw [iotaEs_take_fst hxs]; exact hσ v hv)
    rw [iotaEs_getElem_idx hxs hi he, recArgTys_teleEntry hr.1.nested hiT, ← hEq]
    exact hsl

/-- **A field's slot is typed at the recursor's index entry** where the field is that index,
the field's type and the index's being one term over the parameters: the slot's code is read in
the parameters' context and moved to the recursor's. -/
theorem iota_idxField_dom {rn} (hr : RecSpec rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    (hq : d.allCtors[q]? = some (j, c)) {Δ : List VExpr} {σ : Subst} {ρ : Valuation}
    (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ)
    (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
      TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
    {xs : List TShape} (hxs : xs.length = c.indices.length) {X : TShape} {k i : Nat}
    (hk : k < c.fields.length) (hi : i < c.indices.length) {A : VExpr}
    (hFt : c.fields[k].type = A.liftN k) (hIi : Tj.indices[i]? = some (A.liftN i)) {u : VLevel}
    (hAt : LModel.env.HasType d.uvars d.params.reverse A (.sort u))
    (_he : recNB d + i < (iotaEs d c ls ρ xs X).length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) (recNB d + i))
        (teleEntry (recArgTys d j Tj ls) (recNB d + i))
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
        (Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ))))
        (σ (c.fields.length - 1 - k)) (ρ (c.fields.length - 1 - k)) := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hc := hr.1.ctors hq
  have hlenI : c.indices.length = Tj.indices.length := hc.1.indLen
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hiT : i < Tj.indices.length := hlenI ▸ hi
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  -- the parameters' context and the term
  obtain ⟨hΨi, -⟩ := idxTy_typed hr hls hiT
  have hΨ : ⊢ (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse :=
    onCtx_append_right hΨi
  have hA' : (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse ⊢
      A.instL (d.recLevels.map (·.inst ls)) : .sort (u.inst (d.recLevels.map (·.inst ls))) := by
    have := hAt.instL hlsR; rwa [List.map_reverse] at this
  have hΨl : (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse.length =
      d.params.length := by simp
  -- the two lifts
  have W₁ := iotaCtx_lift_params (d := d) (c := c) (ls := ls)
  have W₂ : Ctx.Lift' (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + i))
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse
      (teleCtx (recArgTys d j Tj ls) (recNB d + i)) := by
    rw [recArgTys_teleCtx hr.1.nested (Nat.le_of_lt hiT)]
    have := Ctx.Lift'.skipN_append (recBinders_lift_params (d := d) (ls := ls))
      ((liftTele (d.allTypes.length + d.allCtors.length) (idxTys d Tj ls)).take i).reverse
    simpa [Lift.skipN_skipN, length_idxTys, Nat.min_eq_left (Nat.le_of_lt hiT)] using this
  -- the field's type in the iota context, and the index's in the recursor's
  have hL : Lookup ((iotaCtx d c).map (·.instL ls)).reverse (c.fields.length - 1 - k)
      ((A.instL (d.recLevels.map (·.inst ls))).lift'
        (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length))) := by
    have hXl : ((iotaCtx d c).map (·.instL ls)).length = recNB d + c.fields.length := by
      simp [iotaCtx, hB]
    have h0 := Lookup.reverse_append ((iotaCtx d c).map (·.instL ls)) (Γ := []) (recNB d + k)
      (by rw [hXl]; omega)
    rw [List.append_nil,
      show ((iotaCtx d c).map (·.instL ls)).length - 1 - (recNB d + k) =
        c.fields.length - 1 - k by rw [hXl]; omega,
      show ((iotaCtx d c).map (·.instL ls)).length - (recNB d + k) = c.fields.length - k by
        rw [hXl]; omega] at h0
    have e1 : ((iotaCtx d c).map (·.instL ls))[recNB d + k]'(by rw [hXl]; omega) =
        (c.fields[k].type.instL (d.recLevels.map (·.inst ls))).liftN
          (d.allTypes.length + d.allCtors.length) k := by
      have h1 : ((iotaCtx d c).map (·.instL ls))[recNB d + k]? = some
          ((c.fields[k].type.instL (d.recLevels.map (·.inst ls))).liftN
            (d.allTypes.length + d.allCtors.length) k) := by
        rw [iotaCtx_instL, List.getElem?_append_right (by simp [hB]), List.getElem?_eq_getElem
          (by simp [hB]; omega)]
        simp only [List.length_map, hB, Nat.add_sub_cancel_left, VExpr.getElem_liftTele,
          List.getElem_map, Nat.zero_add]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
    have e2 : ((A.instL (d.recLevels.map (·.inst ls))).lift'
        (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length))) =
        (((iotaCtx d c).map (·.instL ls))[recNB d + k]'(by rw [hXl]; omega)).liftN
          (c.fields.length - k) := by
      rw [e1, hFt, instL_liftN, liftN'_liftN_lo, liftN_liftN,
        show Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length) =
          Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length)) 0
          from rfl, lift'_consN_skipN]
      congr 1; omega
    rw [e2]; exact h0
  have hEi : teleEntry (recArgTys d j Tj ls) (recNB d + i) =
      (A.instL (d.recLevels.map (·.inst ls))).lift'
        (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + i)) := by
    rw [recArgTys_teleEntry hr.1.nested hiT, lift'_consN_skipN]
    have : (idxTys d Tj ls)[i]'(by simpa using hiT) =
        (A.instL (d.recLevels.map (·.inst ls))).liftN i := by
      have h1 : (idxTys d Tj ls)[i]? = some ((A.instL (d.recLevels.map (·.inst ls))).liftN i) := by
        simp [idxTys, List.getElem?_map, hIi, instL_liftN]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
    rw [this, liftN'_liftN_lo, show (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + i)) =
      Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length + i)) 0 from rfl,
      lift'_consN_skipN, Nat.add_comm]
  -- the stages and valuations agree on the parameters
  have hσ : ∀ v < (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse.length,
      σ ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length)).liftVar v) =
      (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
        ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length + i)).liftVar v) := by
    intro v hv
    rw [hΨl] at hv
    rw [Lift.liftVar_skipN, Lift.liftVar_skipN, iotaEs_take_fst hxs]
    simp only [Lift.liftVar]
    rw [consList_take_map_eq _ (by rw [length_iotaArgs']; omega)
      (show v + (d.allTypes.length + d.allCtors.length + i) < recNB d + i by simp [recNB]; omega)
      (args_getElem?_bv (by simp [recNB]; omega))]
    simp only [VExpr.subst]
    congr 1; simp [recNB]; omega
  have hρ : ∀ v < (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse.length,
      (ρ ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length + c.fields.length)).liftVar v)).LE Δ
      (Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2))
        ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length + i)).liftVar v)) := by
    intro v hv
    rw [hΨl] at hv
    rw [Lift.liftVar_skipN, Lift.liftVar_skipN, List.map_take, iotaEs_snd hxs]
    simp only [Lift.liftVar]
    have hvl : v + (d.allTypes.length + d.allCtors.length + c.fields.length) <
        ((iotaCtx d c).map (·.instL ls)).reverse.length := by
      simp [iotaCtx, hB]; simp [recNB] at hv ⊢; omega
    obtain ⟨_, hlk⟩ := exists_lookup hvl
    rw [ofList_take_eq (by simp [hxs]; omega)
      (show v + (d.allTypes.length + d.allCtors.length + i) < recNB d + i by simp [recNB]; omega)
      (x := ρ (v + (d.allTypes.length + d.allCtors.length + c.fields.length)))]
    · exact .refl (hAdm.wf hlk)
    · rw [show recNB d + i - 1 - (v + (d.allTypes.length + d.allCtors.length + i)) =
          d.params.length - 1 - v by simp [recNB]; omega,
        List.getElem?_append_left (by simp [recNB]; omega),
        List.getElem?_append_left (by simp [recNB]; omega), List.getElem?_map,
        bvars_getElem? (by simp [recNB]; omega)]
      simp only [Option.map_some, vslot, Option.some.injEq]
      congr 1; simp [recNB]; omega
  obtain ⟨a, ha, hsl⟩ := hAdm.lookupCanon hL
  have hI := Interp.relift hΔ hΨ hA' W₁ W₂ W hσ hρ ha
  refine ⟨a, hEi ▸ hI, (hBty hL).apply hAdm ha, ?_⟩
  rw [hEi, ← subst_relift hΨ hA' hσ]
  exact hsl

theorem argsEq_id {Ts : List VExpr} (h : ⊢ Ts.reverse) :
    ArgsEq Ts.reverse Ts (bvars Ts.length 0) (bvars Ts.length 0) := by
  refine ⟨by simp, by simp, ?_⟩
  have e : ∀ i < Ts.reverse.length, (Subst.id : Subst) i = Subst.dflt.consList (bvars Ts.length 0) i := by
    intro i hi; rw [Subst.consList_bvars]; simp at hi; simp [hi, Subst.id]
  exact (((SubstEq.id h).congr_right e).symm h).congr_right e

theorem iotaEs_getElem_major {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length)
    (he : recNB d + c.indices.length < (iotaEs d c ls ρ xs X).length) :
    (iotaEs d c ls ρ xs X)[recNB d + c.indices.length] =
      (.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c), X) := by
  rw [List.getElem_eq_iff]
  simp only [iotaEs]
  rw [List.getElem?_append_right (by simp [hxs])]
  simp [hxs]

theorem consList_map_bvar {σ : Subst} {L : List VExpr} {f : Nat → Nat}
    (h : ∀ i < L.length, L[L.length - 1 - i]? = some (.bvar (f i))) {i : Nat} (hi : i < L.length) :
    Subst.dflt.consList (L.map (·.subst σ)) i = σ (f i) := by
  rw [Subst.consList_lt _ _ _ (by simpa using hi), List.getElem_reverse]
  have := h i hi
  rw [List.getElem?_eq_getElem (by omega)] at this
  simp only [List.getElem_map, List.length_map]
  rw [Option.some.inj this]; rfl

theorem ofList_map_bvar {ρ : Valuation} {L : List VExpr} {f : Nat → Nat}
    (h : ∀ i < L.length, L[L.length - 1 - i]? = some (.bvar (f i))) {i : Nat} (hi : i < L.length) :
    Valuation.ofList (L.map (vslot ρ)) i = ρ (f i) := by
  simp only [Valuation.ofList]
  rw [List.getElem?_reverse (by simpa using hi), List.getElem?_map, List.length_map, h i hi]; rfl

theorem SubstEq.congr_l {Δ : List VExpr} : ∀ {Γ : List VExpr} {σ₁ σ₂ σ₃ : Subst},
    (∀ i < Γ.length, σ₁ i = σ₂ i) → SubstEq Δ σ₂ σ₃ Γ → SubstEq Δ σ₁ σ₃ Γ
  | [], _, _, _, _, _ => .nil
  | A :: Γ, σ₁, σ₂, σ₃, he, W => by
    obtain _ | ⟨W', hA, hh⟩ := W
    have he' : ∀ i < Γ.length, σ₁.tail i = σ₂.tail i := fun i hi => he (i+1) (by simp; omega)
    refine .cons (SubstEq.congr_l he' W') hA ?_
    have hh0 : σ₁.head = σ₂.head := he 0 (by simp)
    have hc := closedN_of_typed (SubstEq.wf W') hA
    rw [hh0, hc.subst_congr fun i hi => he' i hi]
    exact hh

theorem bvars_lift'_consN {f : VExpr} (hf : ∀ l, f.lift' l = f) (np nf TC : Nat) :
    (VExpr.appN f (VExpr.bvars np nf)).lift' (Lift.consN (Lift.skipN .refl TC) nf) =
      ((VExpr.appN f (VExpr.bvars np 0)).lift' (Lift.skipN .refl TC)).lift'
        (Lift.skipN .refl nf) := by
  simp only [VExpr.lift'_appN, hf, List.map_map]
  congr 1
  simp only [VExpr.bvars, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_def, VExpr.lift', Lift.liftVar_consN, Lift.liftVar_skipN, Lift.liftVar]
  congr 1
  split <;> omega

theorem consList_offset {L₁ L₂ : List VExpr} {n : Nat} (h₁ : n ≤ L₁.length) (h₂ : n ≤ L₂.length)
    (h : L₁.take n = L₂.take n) {i : Nat} (hi : i < n) :
    Subst.dflt.consList L₁ (i + (L₁.length - n)) = Subst.dflt.consList L₂ (i + (L₂.length - n)) := by
  rw [Subst.consList_lt _ _ _ (by omega), Subst.consList_lt _ _ _ (by omega),
    List.getElem_reverse, List.getElem_reverse]
  have e1 : L₁.length - 1 - (i + (L₁.length - n)) = n - 1 - i := by omega
  have e2 : L₂.length - 1 - (i + (L₂.length - n)) = n - 1 - i := by omega
  have := congrArg (·[n - 1 - i]?) h
  simp only [List.getElem?_take, ite_eq_left (show n - 1 - i < n by omega)] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simp only [e1, e2]
  exact Option.some.inj this

theorem ofList_offset {L₁ L₂ : List TShape} {n : Nat} (h₁ : n ≤ L₁.length) (h₂ : n ≤ L₂.length)
    (h : L₁.take n = L₂.take n) {i : Nat} (hi : i < n) :
    Valuation.ofList L₁ (i + (L₁.length - n)) = Valuation.ofList L₂ (i + (L₂.length - n)) := by
  simp only [Valuation.ofList]
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
  have e1 : L₁.length - 1 - (i + (L₁.length - n)) = n - 1 - i := by omega
  have e2 : L₂.length - 1 - (i + (L₂.length - n)) = n - 1 - i := by omega
  rw [e1, e2]
  have := congrArg (·[n - 1 - i]?) h
  simp only [List.getElem?_take, ite_eq_left (show n - 1 - i < n by omega)] at this
  rw [this]

/-- **The major premise's input is typed at the recursor's major entry**: the constructor shape at
the fields' slots. Of a structure it is typed at the code the constructor's result gives it, moved
from the constructor's telescope through the iota rule's context to the recursor's; otherwise at the
type former's label-only shape, read over the type former's own telescope and moved to the
recursor's. -/
theorem iota_major_dom' {rn} (hr : RecSpec rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (_hlen : ls.length = d.recUVars) {q : Nat} (hq : d.allCtors[q]? = some (j, c))
    {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst} {ρ : Valuation}
    (_W : SubstEq Δ σ σ ((iotaCtx d c).map (·.instL ls)).reverse)
    (hwρ : ρ.WF Δ ((iotaCtx d c).map (·.instL ls)).reverse)
    {xs : List TShape} (hxs : xs.length = c.indices.length) {X : TShape}
    (_hXc : X.2 = .bot ∨ ∃ k cn ls' ps fl fv, X = Shape.T (n := k+1) (.ctor cn ls' ps fl fv))
    (hXty : (¬∃ c', Tj.ctors = [c']) → ∀ {k as},
      Shape.WF (n := k+1) Δ (.ind Tj.name (d.recLevels.map (·.inst ls)) as .bot) →
      X.HasType Δ (Shape.T (n := k+1) (.ind Tj.name (d.recLevels.map (·.inst ls)) as .bot)))
    (hXw : ∀ o, TShape.WF Δ X o)
    (hDc : Tj.ctors = [c] → ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ →
      ∀ {args₂ : List VExpr}, ArgsEq Γ₂ (indArgTys d Tj (d.recLevels.map (·.inst ls))) args₂ args₂ →
      (args₂.take d.params.length).map (·.subst σ₂) =
        ((iotaCtorArgs d c).take d.params.length).map (·.subst σ) →
      (∀ r (h₂ : r < args₂.length) (h : r < (iotaCtorArgs d c).length), r < d.params.length →
        Interp Δ Γ₂ args₂[r] σ₂ ρ₂ (vslot ρ (iotaCtorArgs d c)[r])) →
      ∃ Dc, Interp Δ Γ₂ (.appN (.const Tj.name (d.recLevels.map (·.inst ls))) args₂) σ₂ ρ₂ Dc ∧
        Dc.HasType Δ .type ∧
        Dc.Slot Δ ((VExpr.appN (.const Tj.name (d.recLevels.map (·.inst ls))) args₂).subst σ₂)
          (.appN (.const c.name (d.recLevels.map (·.inst ls))) ((iotaCtorArgs d c).map (·.subst σ)))
          X)
    (hS : SubstEq Δ (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take
        (recNB d + c.indices.length)).map (·.1.subst σ)))
      (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take
        (recNB d + c.indices.length)).map (·.1.subst σ)))
      (teleCtx (recArgTys d j Tj ls) (recNB d + c.indices.length)))
    (he : recNB d + c.indices.length < (iotaEs d c ls ρ xs X).length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) (recNB d + c.indices.length))
        (teleEntry (recArgTys d j Tj ls) (recNB d + c.indices.length))
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take
          (recNB d + c.indices.length)).map (·.1.subst σ)))
        (Valuation.ofList (((iotaEs d c ls ρ xs X).take
          (recNB d + c.indices.length)).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) (recNB d + c.indices.length)).subst
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take
          (recNB d + c.indices.length)).map (·.1.subst σ))))
        ((iotaEs d c ls ρ xs X)[recNB d + c.indices.length].1.subst σ)
        (iotaEs d c ls ρ xs X)[recNB d + c.indices.length].2 := by
  have hc := hr.1.ctors hq
  have hlenI : c.indices.length = Tj.indices.length := hc.1.indLen
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hlenR : (d.recLevels.map (·.inst ls)).length = d.uvars := by
    simp [VInductDecl.recLevels_length]
  rw [iotaEs_getElem_major hxs he]
  have hpl : d.params.length ≤ recNB d := by simp [recNB]; omega
  have hNB : recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) := by
    simp [recNB]; omega
  rw [hlenI] at hS ⊢ he
  have hEl : ((iotaEs d c ls ρ xs X).take (recNB d + Tj.indices.length)).length =
      recNB d + Tj.indices.length := by rw [List.length_take]; omega
  -- the stage's and valuation's parameter slots are the constructor's parameters'
  have hEget : ∀ r (hr : r < d.params.length),
      ((iotaEs d c ls ρ xs X).take (recNB d + Tj.indices.length))[r]'(by omega) =
        ((iotaCtorArgs d c)[r]'(by simp [iotaCtorArgs, bvars]; omega),
          vslot ρ ((iotaCtorArgs d c)[r]'(by simp [iotaCtorArgs, bvars]; omega))) := by
    intro r hr
    simp only [List.getElem_take, iotaEs]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_map]
    have e : (bvars (recNB d) c.fields.length)[r]'(by simp [bvars]; omega) =
        (iotaCtorArgs d c)[r]'(by simp [iotaCtorArgs, bvars]; omega) := by
      simp only [iotaCtorArgs]
      rw [List.getElem_append_left (by simp [bvars]; omega)]
      simp [bvars, List.getElem_reverse]; omega
    rw [e]
  have hE' : ∀ r (hr : r < d.params.length) i (hi : i <
      ((iotaEs d c ls ρ xs X).take (recNB d + Tj.indices.length)).length), i = r →
      ((iotaEs d c ls ρ xs X).take (recNB d + Tj.indices.length))[i] =
        ((iotaCtorArgs d c)[r]'(by simp [iotaCtorArgs, bvars]; omega),
          vslot ρ ((iotaCtorArgs d c)[r]'(by simp [iotaCtorArgs, bvars]; omega))) := by
    intro r hr i hi e; subst e; exact hEget i hr
  have htele := hr.1.ind.argTele hlsR
  have hTs : indArgTys d Tj (d.recLevels.map (·.inst ls)) =
      d.params.map (·.instL (d.recLevels.map (·.inst ls))) ++ idxTys d Tj ls := by
    simp [indArgTys, idxTys]
  have hΨ : ⊢ ((idxTys d Tj ls).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse) := by
    rw [hTs, List.reverse_append] at htele; exact htele
  have W₂ := lift_tele_prefix (Is := idxTys d Tj ls) (recBinders_lift_params (d := d) (ls := ls))
    (i := Tj.indices.length) (by simp)
  rw [← recArgTys_teleCtx hr.1.nested (Nat.le_refl _),
    List.take_of_length_le (by simp)] at W₂
  have Wτ := hS.lift_l W₂ hΨ
  have hall := argsEq_id htele
  rw [show (indArgTys d Tj (d.recLevels.map (·.inst ls))).reverse = (idxTys d Tj ls).reverse ++
    (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse by
      rw [hTs, List.reverse_append], length_indArgTys] at hall
  rcases single_or_not Tj.ctors with hst | hst
  · obtain ⟨c', h1⟩ := hst
    have e : c = c' := by have := hc.1.mem; rw [h1] at this; exact List.mem_singleton.1 this
    subst e
    have hlb : (bvars (d.params.length + Tj.indices.length) 0).length =
        d.params.length + Tj.indices.length := by simp [bvars]
    have hbv : ∀ r (hr : r < d.params.length + Tj.indices.length),
        (bvars (d.params.length + Tj.indices.length) 0)[r]'(by omega) =
          .bvar (d.params.length + Tj.indices.length - 1 - r) := by
      intro r hr; simp [bvars, List.getElem_reverse]
    have hlift : ∀ r, r < d.params.length →
        (Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) Tj.indices.length).liftVar
          (d.params.length + Tj.indices.length - 1 - r) =
        (recNB d + Tj.indices.length) - 1 - r := by
      intro r hr
      rw [Lift.liftVar_consN_skipN]; simp only [liftVar]
      rw [ite_eq_right (by omega)]; omega
    obtain ⟨Dc, hDI, hDT, hDS⟩ := hDc h1 (ρ₂ := fun i => Valuation.ofList
        (((iotaEs d c ls ρ xs X).take (recNB d + Tj.indices.length)).map (·.2))
        ((Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length))
          Tj.indices.length).liftVar i)) Wτ hall (by
        apply List.ext_getElem (by simp [bvars, iotaCtorArgs])
        intro r h₁ h₂
        have hr : r < d.params.length := by simpa [bvars] using h₁
        simp only [List.getElem_map, List.getElem_take]
        rw [hbv r (by omega)]
        simp only [VExpr.subst, Subst.lift_l]
        rw [hlift r hr, Subst.consList_lt _ _ _ (by rw [List.length_map, hEl]; omega)]
        simp only [List.getElem_reverse, List.getElem_map, List.length_map]
        rw [hE' r hr _ _ (by simp only [hEl]; omega)])
      (fun r h₂ h hr => by
        rw [hbv r (by omega)]
        obtain ⟨A, hlk⟩ := Lookup.exists_of_lt (Γ := (idxTys d Tj ls).reverse ++
          (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse)
          (i := d.params.length + Tj.indices.length - 1 - r) (by simp [idxTys]; omega)
        refine .bvar hlk ?_
        simp only [Valuation.ofList]
        rw [hlift r hr]
        have hi : (recNB d + Tj.indices.length) - 1 - r <
            (((iotaEs d c ls ρ xs X).take (recNB d + Tj.indices.length)).map (·.2)).reverse.length := by
          simp only [List.length_reverse, List.length_map, hEl]; omega
        rw [List.getElem?_eq_getElem hi, Option.getD_some]
        simp only [List.getElem_reverse, List.getElem_map, List.length_map]
        rw [hE' r hr _ _ (by simp only [hEl]; omega)]
        have hvw : (vslot ρ (iotaCtorArgs d c)[r]).WF Δ := by
          have : (iotaCtorArgs d c)[r] = .bvar (d.params.length - 1 - r +
              (d.allTypes.length + d.allCtors.length + c.fields.length)) := by
            simp only [iotaCtorArgs]
            rw [List.getElem_append_left (by simp [bvars]; omega)]
            simp [bvars, List.getElem_reverse]
          rw [this]
          have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
          obtain ⟨_, hlk⟩ := Lookup.exists_of_lt (Γ := ((iotaCtx d c).map (·.instL ls)).reverse)
            (i := d.params.length - 1 - r + (d.allTypes.length + d.allCtors.length + c.fields.length))
            (by simp [iotaCtx, hB]; omega)
          exact hwρ hlk
        exact .refl hvw)
    have hI' := hDI.weak' hΨ W₂ (fun _ => rfl)
    refine ⟨Dc, ?_, hDT, ?_⟩
    · rw [recArgTys_teleEntry_major hr.1.nested]; exact hI'
    · rw [recArgTys_teleEntry_major hr.1.nested, subst_lift', majBase]
      simpa [subst_appN, VExpr.subst] using hDS
  · generalize hσ₂ : Subst.dflt.consList (((iotaEs d c ls ρ xs X).take
      (recNB d + Tj.indices.length)).map (·.1.subst σ)) = σ₂ at Wτ ⊢
    generalize Valuation.ofList (((iotaEs d c ls ρ xs X).take
      (recNB d + Tj.indices.length)).map (·.2)) = ρ₂
    have hI := indAtom_interp_at (s := Tj.name) hr.1.ind hlsR hlenR hΔ Wτ
      (ρ := fun i => ρ₂ ((Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length))
        Tj.indices.length).liftVar i)) (by simp) hall
    have hwi := hI.wf
    have hI' := hI.weak' hΨ W₂ (fun _ => rfl)
    refine ⟨_, ?_, .ind hwi (fun _ _ _ => Bool.le_true _) (.bot (.sort rfl)), ?_, ?_⟩
    · rw [recArgTys_teleEntry_major hr.1.nested]; exact hI'
    · exact TShape.Named.of_not_struct (hXty hst hwi) hr.1.ind hst (hXw _)
    · rw [recArgTys_teleEntry_major hr.1.nested, subst_lift', majBase, subst_appN]
      exact ⟨hwi.1, ⟨_, _, hwi.1, .inl rfl⟩, trivial⟩


theorem teleEntry_eq {Ts : List VExpr} {r : Nat} (h : r < Ts.length) : teleEntry Ts r = Ts[r] := by
  unfold teleEntry; rw [List.getElem?_eq_getElem h]; rfl


section
variable {d : VInductDecl} {c : VConstructor} {ls : List VLevel}

theorem iotaEs_take_snd_bv {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) {r : Nat} (hr : r ≤ recNB d) :
    ((iotaEs d c ls ρ xs X).take r).map (·.2) =
      (((iotaArgs d c).map (·.instL ls)).take r).map (vslot ρ) := by
  rw [List.map_take, iotaEs_snd hxs, iotaArgs_eq, List.map_take, List.append_assoc,
    List.append_assoc, List.map_append, List.take_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (by simp; omega)]

theorem iotaEs_getElem_bv {ρ : Valuation} {xs : List TShape} {X : TShape}
    (hxs : xs.length = c.indices.length) {r : Nat} (hr : r < recNB d)
    (he : r < (iotaEs d c ls ρ xs X).length) :
    (iotaEs d c ls ρ xs X)[r] = (((iotaArgs d c).map (·.instL ls))[r]'(by
      rw [length_iotaArgs']; omega), vslot ρ (((iotaArgs d c).map (·.instL ls))[r]'(by
      rw [length_iotaArgs']; omega))) := by
  have e1 : ((iotaArgs d c).map (·.instL ls))[r]'(by rw [length_iotaArgs']; omega) =
      .bvar (recNB d - 1 - r + c.fields.length) := by
    rw [List.getElem_eq_iff]; exact args_getElem?_bv hr
  rw [e1, List.getElem_eq_iff]
  simp only [iotaEs]
  rw [List.getElem?_append_left (by simp [hxs]; omega), List.getElem?_append_left (by simp; omega)]
  simp [bvars_getElem? hr]

end

theorem tele_entry_ctx {Ds Γ : List VExpr} (h : ⊢ (Ds.reverse ++ Γ)) {i : Nat}
    (hi : i < Ds.length) : ∃ u, (Ds.take i).reverse ++ Γ ⊢ Ds[i] : .sort u := by
  have e : Ds.reverse ++ Γ = (Ds.drop (i + 1)).reverse ++ (Ds[i] :: ((Ds.take i).reverse ++ Γ)) := by
    have e := List.take_append_drop (i + 1) Ds
    calc Ds.reverse ++ Γ = (Ds.take (i + 1) ++ Ds.drop (i + 1)).reverse ++ Γ := by rw [e]
      _ = _ := by rw [List.reverse_append, take_succ_reverse hi]; simp
  rw [e] at h
  exact (onCtx_append_right h).2

/-- **The indices read as arguments of the motive's telescope** form a typed stage, their types
being the recursor's index entries'. -/
theorem motive_stage {rn} (hr : RecSpec rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.recUVars) {q : Nat} (hq : d.allCtors[q]? = some (j, c))
    {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst}
    (W : SubstEq Δ σ σ ((iotaCtx d c).map (·.instL ls)).reverse)
    (hctx : ⊢ ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
      (idxTys d Tj ls)).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse)) :
    ∀ i ≤ c.indices.length,
      SubstEq Δ (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
        (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
        (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse)
  | 0, _ => by simpa using W
  | i + 1, hi => by
    have hc := hr.1.ctors hq
    have hlenI : c.indices.length = Tj.indices.length := hc.1.indLen
    have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
    have IH := motive_stage hr hls hlen hq hΔ W hctx i (by omega)
    have hiI : i < (idxArgs d c ls).length := by simp; omega
    have hiD : i < (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hiI, Option.toList_some, List.map_append,
      List.map_singleton, Subst.consList_concat, List.take_add_one, List.getElem?_eq_getElem hiD,
      Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append]
    -- the entry's typing in its context
    have hsplit : (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls)).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse =
        ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls)).drop (i + 1)).reverse ++
        (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls))[i]) :: (((liftTele (d.allTypes.length + d.allCtors.length +
            c.fields.length) (idxTys d Tj ls)).take i).reverse ++
            ((iotaCtx d c).map (·.instL ls)).reverse)) := by
      have e := List.take_append_drop (i + 1) (liftTele (d.allTypes.length + d.allCtors.length +
        c.fields.length) (idxTys d Tj ls))
      calc _ = ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
              (idxTys d Tj ls)).take (i + 1) ++ (liftTele (d.allTypes.length + d.allCtors.length +
                c.fields.length) (idxTys d Tj ls)).drop (i + 1)).reverse ++
              ((iotaCtx d c).map (·.instL ls)).reverse := by rw [e]
        _ = _ := by rw [List.reverse_append, take_succ_reverse hiD]; simp
    rw [hsplit] at hctx
    have ⟨_, u, hDt⟩ : ⊢ (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls))[i]) :: (((liftTele (d.allTypes.length + d.allCtors.length +
            c.fields.length) (idxTys d Tj ls)).take i).reverse ++
            ((iotaCtx d c).map (·.instL ls)).reverse)) := onCtx_append_right hctx
    refine .cons IH hDt ?_
    show Δ ⊢ ((idxArgs d c ls)[i]).subst σ ≡ ((idxArgs d c ls)[i]).subst σ :
      ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length) (idxTys d Tj ls))[i]).subst
        (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
    -- the recursor's argument typing
    have hargs := (hr.1.args hq hls hlen).subst hΔ W
    have hl : ((iotaArgs d c).map (·.instL ls)).length = recNB d + c.indices.length + 1 :=
      length_iotaArgs'
    have hl0 : (iotaArgs d c).length = recNB d + c.indices.length + 1 := by simpa using hl
    have hRl : (recArgTys d j Tj ls).length = recNB d + c.indices.length + 1 := by
      rw [recArgTys_split hr.1.nested]; simp [length_recBinders, hlenI]; omega
    have hge := SubstEq.getElemDF' (Γ := Δ) (Δ := []) (τ := Subst.dflt) (τ' := Subst.dflt) _ rfl
      (As := recArgTys d j Tj ls) (by rw [List.append_nil]; exact hargs.2.2) (by simpa using hargs.1)
      (by simpa using hargs.1) (recNB d + i) (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_map, ← List.map_take] at hge
    have e1 : ((iotaArgs d c)[recNB d + i]'(by omega)).instL ls = (idxArgs d c ls)[i] := by
      have := args_getElem?_idx (d := d) (c := c) (ls := ls) (r := i) (by omega)
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hiI] at this
      simpa using this
    rw [e1, ← teleEntry_eq (Ts := recArgTys d j Tj ls) (r := recNB d + i) (by omega),
      recArgTys_teleEntry hr.1.nested (by omega)] at hge
    obtain ⟨hΨ, u', hIs⟩ := idxTy_typed hr hls (i := i) (by omega)
    rw [getElem_liftTele_lift' (by simp; omega), subst_relift hΨ hIs
      (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i)
      (σ₂ := Subst.dflt.consList ((((iotaArgs d c).map (·.instL ls)).take (recNB d + i)).map
        (·.subst σ)))
      (fun v hv => stage_agree (d := d) (c := c) (ls := ls) (by omega) v (by simp at hv; omega))]
    simp only [List.map_take] at hge ⊢
    exact hge

end

/-! ## Telescope bookkeeping -/

theorem argsEq_prefix {Δ Ts p : List VExpr} (h : ArgsEq Δ Ts p p) {r : Nat} (hr : r ≤ Ts.length) :
    SubstEq Δ (Subst.dflt.consList (p.take r)) (Subst.dflt.consList (p.take r)) (teleCtx Ts r) := by
  have h' : ArgsEq Δ (Ts.take r ++ Ts.drop r) p p := by rw [List.take_append_drop]; exact h
  have := (ArgsEq.takeLen h').2.2
  rwa [List.length_take, Nat.min_eq_left hr] at this

theorem lookup_tele {Ts : List VExpr} {r : Nat} (hr : r < Ts.length) :
    Lookup Ts.reverse (Ts.length - 1 - r) (Ts[r].liftN (Ts.length - r)) := by
  have := Lookup.reverse_append Ts (Γ := []) r hr
  rwa [List.append_nil] at this

theorem subst_liftN_take (e : VExpr) {L : List VExpr} {r : Nat} :
    (e.liftN (L.length - r)).subst (Subst.dflt.consList L) =
      e.subst (Subst.dflt.consList (L.take r)) := by
  have e1 : L.length - r = (L.drop r).length := by simp
  have e2 : Subst.dflt.consList L = (Subst.dflt.consList (L.take r)).consList (L.drop r) := by
    rw [← Subst.consList_append, List.take_append_drop]
  rw [e1, e2, liftN_subst_consList]

theorem subst_relift' {N : Nat} {t : VExpr} (hcl : t.ClosedN N) {l₁ l₂ : Lift}
    {σ₁ σ₂ : Subst} (hσ : ∀ i < N, σ₁ (l₁.liftVar i) = σ₂ (l₂.liftVar i)) :
    (t.lift' l₁).subst σ₁ = (t.lift' l₂).subst σ₂ := by
  rw [subst_lift', subst_lift']
  exact hcl.subst_congr fun i hi => hσ i hi

theorem closedN_appN_bvars {f : VExpr} (hf : f.ClosedN 0) (N : Nat) :
    (VExpr.appN f (bvars N 0)).ClosedN N := by
  suffices ∀ (L : List VExpr) (g : VExpr), g.ClosedN N → (∀ a ∈ L, a.ClosedN N) →
      (VExpr.appN g L).ClosedN N from
    this _ _ (hf.mono (Nat.zero_le _)) fun a ha => by
      simp only [bvars, List.mem_map, List.mem_reverse, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha; simp [ClosedN]; omega
  intro L
  induction L with
  | nil => intro g hg _; exact hg
  | cons a L ih => intro g hg hL; exact ih _ ⟨hg, hL a (.head _)⟩ fun b hb => hL b (.tail _ hb)

theorem majBase_closed {d : VInductDecl} {Tj : VInductiveType} {ls : List VLevel} :
    (majBase d Tj ls).ClosedN (d.params.length + Tj.indices.length) := by
  unfold majBase; exact closedN_appN_bvars (f := VExpr.const Tj.name (d.recLevels.map (·.inst ls))) trivial _

theorem forall₂_replicate_right' {α β : Type _} {R : α → β → Prop} {b : β} :
    ∀ (L : List α), (∀ a ∈ L, R a b) → List.Forall₂ R L (List.replicate L.length b)
  | [], _ => .nil
  | _ :: L, h => .cons (h _ (.head _)) (forall₂_replicate_right' L fun a ha => h a (.tail _ ha))

set_option maxHeartbeats 1000000 in
theorem iota_fromG {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none)
    (hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true)
    (hcase : ¬IsEtaCtor c.name ∨ IsEtaCtor c.name ∧ HeadProjAllowed d Tj ls c)
    (hty : SoundTy ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
      ((iotaTy d j c).instL ls))
    (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
      TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
    {Δ σ ρ} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  have hΓ := hr.ctx' hls hq
  have hc := hr.1.ctors hq
  have hlenI : c.indices.length = Tj.indices.length := hc.1.indLen
  have hTj : d.allTypes[j]? = some Tj := by
    exact VInductDecl.allTypes_getElem?_of_types hr.1.ind.type
  have hj : j < d.allTypes.length := (List.getElem?_eq_some_iff.1 hTj).1
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hlenR : (d.recLevels.map (·.inst ls)).length = d.uvars := by
    simp [VInductDecl.recLevels_length]
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hΓl : ((iotaCtx d c).map (·.instL ls)).reverse.length = recNB d + c.fields.length := by
    simp [iotaCtx, hB]; omega
  have hlkv : ∀ v, v < recNB d + c.fields.length →
      ∃ A, Lookup ((iotaCtx d c).map (·.instL ls)).reverse v A :=
    fun v hv => exists_lookup (by rw [hΓl]; exact hv)
  have hIv : ∀ v, v < recNB d + c.fields.length →
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse (.bvar v) σ ρ (ρ v) := by
    intro v hv; obtain ⟨_, hlk⟩ := hlkv v hv; exact .bvar hlk (.refl (hwρ hlk))
  -- saturate the right side's approximant
  obtain ⟨m', a, hm', hle, ha, hsl⟩ := hty hAdm h
  by_cases hb : m'.2.IsBot
  · exact Interp.of_bot (TShape.le_bot hΔ (Shape.WF.eq_bot_of_isBot hm'.wf hb) hle)
  -- the constructor shape at the fields' slots
  have hcargs := hr.1.ctorArgs hq hls hlen
  have hTsC : ⊢ (ctorArgTys d c (d.recLevels.map (·.inst ls))).reverse := hc.tele' hlsR
  have hNn : recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) := by
    simp [recNB]; omega
  have hcI : ∀ a ∈ iotaCtorArgs d c,
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ (vslot ρ a) := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hIv _ (by omega)
    · obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hIv _ (by omega)
  have hargs := hr.1.args hq hls hlen
  have hgb : ∀ a ∈ iotaCtorArgs d c, ∀ y, Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      a σ ρ y → y.LE Δ (vslot ρ a) := by
    intro a ha y hy
    rcases List.mem_append.1 ha with ha | ha <;>
    · obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hy.le_bvar
  have hfvl : ∀ {K} {fv : List (Shape K)}, List.Forall₂ (fun a x => (vslot ρ a).LE Δ x.T)
      ((iotaCtorArgs d c).drop d.params.length) fv → fv.length = c.fields.length := by
    intro K fv h
    have := Lean4Lean.List.Forall₂.length_eq h
    rw [iotaCtorArgs_drop] at this; simp [bvars] at this; omega
  -- the major premise's input: the constructor shape at the fields' slots, or `⊥` at a structure
  -- with η whose fields' slots are all `⊥`
  obtain ⟨K, X, hXl, hXI, hXc, hXty, hXo, hDc, hyXb, hwit, hleafX⟩ : ∃ (K : Nat) (X : TShape),
      X.1 = K + 1 ∧
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
        (.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)) σ ρ X ∧
      (X.2 = .bot ∨ ∃ k cn ls' ps fl fv, X = Shape.T (n := k+1) (.ctor cn ls' ps fl fv)) ∧
      ((¬∃ c', Tj.ctors = [c']) → ∀ {k as},
        Shape.WF (n := k+1) Δ (.ind Tj.name (d.recLevels.map (·.inst ls)) as .bot) →
        X.HasType Δ (Shape.T (n := k+1) (.ind Tj.name (d.recLevels.map (·.inst ls)) as .bot))) ∧
      (∀ o, TShape.WF Δ X o) ∧
      (Tj.ctors = [c] → ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ →
        ∀ {args₂ : List VExpr}, ArgsEq Γ₂ (indArgTys d Tj (d.recLevels.map (·.inst ls))) args₂ args₂ →
        (args₂.take d.params.length).map (·.subst σ₂) =
          ((iotaCtorArgs d c).take d.params.length).map (·.subst σ) →
        (∀ r (h₂ : r < args₂.length) (h : r < (iotaCtorArgs d c).length), r < d.params.length →
          Interp Δ Γ₂ args₂[r] σ₂ ρ₂ (vslot ρ (iotaCtorArgs d c)[r])) →
        ∃ Dc, Interp Δ Γ₂ (.appN (.const Tj.name (d.recLevels.map (·.inst ls))) args₂) σ₂ ρ₂ Dc ∧
          Dc.HasType Δ .type ∧
          Dc.Slot Δ ((VExpr.appN (.const Tj.name (d.recLevels.map (·.inst ls))) args₂).subst σ₂)
            (.appN (.const c.name (d.recLevels.map (·.inst ls))) ((iotaCtorArgs d c).map (·.subst σ)))
            X) ∧
      (∀ y, Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
        (.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)) σ ρ y →
        y.LE Δ X) ∧
      (∀ (xs₀ : List TShape) k, K + 1 ≤ k →
        RecWitness Δ d j Tj ls (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
          (xs₀ ++ [Shape.T (X.2.lift k)]) q c
          (((iotaCtorArgs d c).drop d.params.length).map (·.subst σ))) ∧
      (∀ k, K + 1 ≤ k → List.Forall₂ (TShape.LE Δ) ((bvars c.fields.length 0).map (vslot ρ))
        (padSlots c.fields.length (fieldSlots (Shape.T (X.2.lift k))))) := by
    have e : (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length =
        ((iotaCtorArgs d c).take d.params.length).map (·.subst σ) := by
      rw [← List.map_take, iotaArgs_take_params]
    have hlab := hc.argsEq hlsR hlenR (hcargs.subst hΔ W)
    rw [← List.map_take, ← List.map_drop] at hlab
    -- with η the witness reads the major premise's projections, which are the fields
    have hwE : IsEtaCtor c.name → HeadProjAllowed d Tj ls c → ∀ xs,
        RecWitness Δ d j Tj ls (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
          xs q c (((iotaCtorArgs d c).drop d.params.length).map (·.subst σ)) := by
      intro heta hpa xs
      have hrG : RecSpecG rn d j Tj := .inl hr
      obtain ⟨dH, tH, TH, cH, hcH, h1, hTI, hIS, hTjI, -, -, -, -⟩ := hrG.eta_head hls hq heta
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcH
      have hname : headName Tj = Tj.name := by simp [headName, hr.1.nested]
      rw [hname] at hIS
      have hpA := hargs.subst hΔ W
      obtain ⟨e₀, e₀', he₀, he₀', u₀, hS₀, hX⟩ := hrG.major_defeq hls hTjI hΔ hpA
      rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested, hname] at hX
      have hlastT : (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).getLast? =
          some (.appN (.const c.name (d.recLevels.map (·.inst ls)))
            ((iotaCtorArgs d c).map (·.subst σ))) := by
        rw [iotaArgs_split]; simp [subst_appN, VExpr.subst]
      cases he₀.symm.trans hlastT; cases he₀'.symm.trans hlastT
      have hsplitC : (iotaCtorArgs d c).map (·.subst σ) =
          ((iotaCtorArgs d c).take d.params.length).map (·.subst σ) ++
            ((iotaCtorArgs d c).drop d.params.length).map (·.subst σ) := by
        rw [← List.map_append, List.take_append_drop]
      have Wf := (hcargs.subst hΔ W).2.2
      rw [hsplitC] at Wf hX
      rw [← e] at Wf hX
      have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
      have hlp : ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take
          d.params.length).length = d.params.length := by
        rw [List.length_take, hpA.1]; simp [recNB] at hpl ⊢; omega
      have hFl : (((iotaCtorArgs d c).drop d.params.length).map (·.subst σ)).length =
          c.fields.length := by simp [iotaCtorArgs, bvars]
      have hPA := hpa hc
      rw [headLvls_of_none hr.1.nested] at hPA
      have hpm := hIS.projs_mk h1 hlsR hlenR hTI hc hΔ hlp hFl (params_substEq hpA) Wf hX hPA
      rw [e, ← hsplitC] at hpm
      refine ⟨hq, .inr (.inr ⟨hrel, heta, hpa, _, hlastT, ?_⟩)⟩
      rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested, hname, e]; exact hpm
    have hsplit : (¬IsEtaCtor c.name ∨ ∃ a ∈ (iotaCtorArgs d c).drop d.params.length,
        ¬(vslot ρ a).2.IsBot) ∨ (IsEtaCtor c.name ∧ HeadProjAllowed d Tj ls c ∧
        ∀ a ∈ (iotaCtorArgs d c).drop d.params.length, (vslot ρ a).2 = .bot) := by
      rcases hcase with heta | ⟨heta, hpa⟩
      · exact .inl (.inl heta)
      by_cases hnb : ∃ a ∈ (iotaCtorArgs d c).drop d.params.length, ¬(vslot ρ a).2.IsBot
      · exact .inl (.inr hnb)
      refine .inr ⟨heta, hpa, fun a ha => ?_⟩
      have hw : (vslot ρ a).WF Δ := by
        have ha' := ha
        rw [iotaCtorArgs_drop] at ha'
        obtain ⟨i, hi, rfl⟩ := mem_bvars ha'; exact (hIv _ (by omega)).wf
      by_cases h : (vslot ρ a).2.IsBot
      · exact Shape.WF.eq_bot_of_isBot hw h
      · exact absurd ⟨a, ha, h⟩ hnb
    rcases hsplit with hnd | ⟨heta, hpa, hbot⟩
    · -- the constructor shape
      obtain ⟨K, fv, hXI, hfvw, hfvle, -, -, -, -, hcode⟩ := ctorApp_interp hΔ W hc hcδ hci
        hlsR hlenR hrel hnd hcargs hcI
        (fun r hr' => iota_ctor_dom hAdm hBty (g := vslot ρ) (fun _ => rfl) hTsC r hr')
      have hXw := hXI.wf
      refine ⟨K, _, rfl, hXI, .inr ⟨K, _, _, _, _, fv, rfl⟩,
        fun hns {_ _} hwi => .ctor hXw hwi (.bot (.sort rfl)) hc rfl
          (fun h1 _ => absurd ⟨c, h1⟩ hns) hrel, fun _ => hXw,
        fun h1 _ _ _ W₂ _ hargs₂ hpar hin₂ => hcode h1 W₂ hargs₂ hpar hin₂,
        fun y hy => ctorApp_le hΔ W hc hcδ hci hlsR hlenR hcargs hgb hfvle hy,
        fun xs₀ k hk => ?_, fun k hk => ?_⟩
      · rcases hcase with heta | ⟨heta, hpa⟩
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine ⟨hq, .inl ⟨hrel, heta, k', _, _, _, fv.map (Shape.lift k'), ?_, by
            rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested, e]; exact hlab⟩⟩
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.getD_some]
          rfl
        · exact hwE heta hpa _
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'' : K ≤ k' := by omega
        show List.Forall₂ _ _ (padSlots _ ((fv.map (Shape.lift k')).map (·.T)))
        rw [padSlots_of_length (by simp [hfvl hfvle])]
        rw [iotaCtorArgs_drop] at hfvle
        rw [List.map_map]
        exact Forall₂.map_iff.2 (Forall₂.imp hfvle fun a ha y hy h =>
          h.trans hΔ (TShape.self_le_lift hΔ hk'' (hfvw y hy)))
    -- every field's slot is `⊥`: so is the major premise's input
    refine ⟨0, Shape.T (n := 1) .bot, rfl, .bot, .inl rfl,
      fun _ {_ _} hwi => .bot (.ind hwi (fun _ _ _ => Bool.le_true' _) (.bot (.sort rfl))),
      fun _ => Shape.WF.bot_mem,
      fun _ _ _ _ _ _ _ _ _ => ⟨TShape.bot, .bot, .bot (.sort rfl),
        TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩,
      fun y hy => TShape.bot_le' (ctorApp_le_bot_eta hΔ W hc hcδ hci hlsR hlenR heta hcargs
        (fun a ha => hgb a (List.mem_of_mem_drop ha)) hbot hy),
      fun xs₀ k _ => hwE heta hpa _, fun k _ => ?_⟩
    have e0 : fieldSlots (Shape.T ((Shape.bot (n := 1)).lift k)) = [] := by
      rw [Shape.lift_bot]; cases k <;> rfl
    rw [e0]
    simp only [padSlots, List.nil_append, List.take_replicate, Nat.min_self]
    rw [iotaCtorArgs_drop] at hbot
    have := forall₂_replicate_right' (R := TShape.LE Δ) (b := TShape.bot)
      ((bvars c.fields.length 0).map (vslot ρ)) fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact TShape.bot_le' (hbot a ha)
    simpa using this
  -- the motive's spine
  have hlkM := motive_lookup (d := d) (j := j) (c := c) (ls := ls) hr.1.nested hTj
  obtain ⟨P0, hP0, hsl0⟩ := hAdm.lookupCanon hlkM
  obtain ⟨_, hLt⟩ := Lookup.Ltype hΓ hlkM
  obtain ⟨hctxM, _, hBM⟩ := foralls_tele hΓ hLt
  have ha' := ha
  rw [iotaTy_eq] at ha'
  cases ha' with
  | bot => exact absurd (by rw [hsl.1.hasType.bot_r hΔ rfl]; exact Shape.isBot_bot) hb
  | @app _ _ _ _ _ _ nk gk y a0 Ak hFk hy hev hle' hst =>
  have hWk := motive_stage hr hls hlen hq hΔ W hctxM c.indices.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hWk
  have hDl : (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
      (idxTys d Tj ls)).length = c.indices.length := by simp [hlenI]
  obtain ⟨xs, Gk, Pk, hxl, hxw, hFG, hGkw, hPkG, hPkI, hdom, hrep⟩ :=
    spine_lower hΔ hctxM hBM hwρ hP0 hsl0.1.forget (fun h => h.le_bvar) (hAdm.wf hlkM)
      (idxArgs d c ls) (by simp [hlenI]) (by rw [length_idxArgs]; exact hWk) hFk
  rw [length_idxArgs] at hxl hPkI
  rw [List.drop_eq_nil_of_le (by simp [hlenI]), VExpr.foralls_nil] at hPkI
  obtain ⟨nG, AG, gG, rfl⟩ := named_pi_lam hΔ hPkI hPkG hFG
  have hAG := named_lam_label hΔ hPkI hPkG
  have hwGk : Shape.WF (n := nG+1) Δ (.lam AG gG) := hGkw
  -- the major premise's approximant is below its input
  have hyX : y.LE Δ X := hyXb y hy
  have hevG : TEvaluates Δ gG AG
      ((VExpr.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)).subst σ) X a0 :=
    ((hev.trans hΔ (hFG.lam_decomp hΔ hwGk (.refl hwGk.2.2.1))).retype
      (TShape.LE.lam_dom hFG)).mono_inp hΔ hyX
  have hdty : a.HasType Δ .type := (lookup_sort_typed hΔ hPkI hPkG hevG).mono_l hΔ hle'
  -- the recursor's arguments and their inputs
  have hxs : xs.length = c.indices.length := hxl
  have hesf := iotaEs_fst (d := d) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs
  have hesl : (iotaEs d c ls ρ xs X).length = recNB d + c.indices.length + 1 := by
    have := congrArg List.length hesf
    rw [List.length_map, length_iotaArgs'] at this; exact this
  have hesσ : (iotaEs d c ls ρ xs X).map (·.1.subst σ) =
      ((iotaArgs d c).map (·.instL ls)).map (·.subst σ) := by
    rw [← hesf, List.map_map]; rfl
  let K' := max m'.1 (max (K + 1) (((iotaEs d c ls ρ xs X).map fun p => p.2.1).foldr max 0))
  have hK1 : m'.1 ≤ K' := Nat.le_max_left ..
  have hK2 : K + 1 ≤ K' := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hK3 : ∀ p ∈ iotaEs d c ls ρ xs X, p.2.1 ≤ K' := fun p hp =>
    Nat.le_trans (le_foldr_max (fun p : VExpr × TShape => p.2.1) hp)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have hlw : (m'.lift K').WF Δ := (Shape.lift_wf hK1).2 hm'.wf
  have hlnb : ¬ (m'.lift K').2.IsBot := fun h => hb ((Shape.lift_isBot hK1).1 h)
  have hmem : ∀ p ∈ iotaEs d c ls ρ xs X,
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse p.1 σ ρ p.2 := by
    intro p hp
    simp only [iotaEs, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨a, ha, rfl⟩ | hp) | rfl
    · obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hIv _ (by omega)
    · obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zip, length_idxArgs, hxs, Nat.min_self] at hr'
      rw [List.getElem_zip]
      obtain ⟨_, _, _, _, h⟩ := hdom r (by simp; omega) (by omega) (by simp; omega)
      exact h
    · exact hXI
  rw [← hesf]
  refine (recApp_interp hΔ W (.inl hr) hδ hi hls hlen (es := iotaEs d c ls ρ xs X)
    (by rw [hesf]; exact hargs) hlw hlnb (fun p hp => ⟨hmem p hp, hK3 p hp⟩) ?_ ?_ ?_ ?_ ?_
    (q := q) (c := c) (fs := ((iotaCtorArgs d c).drop d.params.length).map (·.subst σ))
    (dc := a)).mono hΔ (hle.trans hΔ (TShape.LE.le_lift hΔ hK1 hm'.wf))
  · -- the inputs' codes
    intro r hr'
    rcases Nat.lt_or_ge r (recNB d) with hrN | hrN
    · have := iota_rec_dom hAdm hBty (g := vslot ρ) (fun _ => rfl) hr.1.nested (hr.tele' hls)
        (args := (iotaArgs d c).map (·.instL ls)) rfl (by simpa using hargs.1) r hrN
        (by rw [length_iotaArgs']; omega)
      rw [iotaEs_take_fst hxs, iotaEs_take_snd_bv hxs (Nat.le_of_lt hrN), iotaEs_getElem_bv hxs hrN hr']
      exact this
    rcases Nat.lt_or_ge r (recNB d + c.indices.length) with hrK | hrK
    · obtain ⟨i, rfl⟩ : ∃ i, r = recNB d + i := ⟨r - recNB d, by omega⟩
      have hiK : i < c.indices.length := by omega
      obtain ⟨d0, hd0, hd0ty, hd0sl, -⟩ := hdom i (by simp; omega) (by omega) (by simp; omega)
      exact iota_idx_dom hr hls hq hΔ hxs hiK (motive_stage hr hls hlen hq hΔ W hctxM i (Nat.le_of_lt hiK))
        (Valuation.WF.pushList _ (xs.take i) hwρ (by simp; omega)
          (fun x hx => hxw x (List.mem_of_mem_take hx))) (by simp; omega) hd0 hd0ty hd0sl hr'
    · obtain rfl : r = recNB d + c.indices.length := by omega
      have hS := argsEq_prefix (hargs.subst hΔ W) (r := recNB d + c.indices.length)
        (by rw [recArgTys_split hr.1.nested]; simp [length_recBinders, hlenI])
      rw [← List.map_take, ← iotaEs_take_fst (ρ := ρ) (X := X) hxs] at hS
      exact iota_major_dom' hr hls hlen hq hΔ W hwρ hxs hXc hXty hXo hDc hS hr'
  · -- the witness
    intro xs' hxs'
    unfold iotaEs at hxs'
    obtain ⟨xs₀, x, rfl, -, hx⟩ := Forall₂.append_single_inv hxs'
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hesσ]
    exact hwit xs₀ k (by have : K' ≤ k := hk; omega)
  · -- the leaf
    intro xs' hxs'
    have hxs'' := hxs'
    unfold iotaEs at hxs''
    obtain ⟨xs₀, x, rfl, hxs₀, hx⟩ := Forall₂.append_single_inv hxs''
    obtain ⟨k, hk, rfl⟩ := hx
    have hagree : ∀ i < ((iotaCtx d c).map (·.instL ls)).reverse.length,
        iotaStage d (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
          (((iotaCtorArgs d c).drop d.params.length).map (·.subst σ)) i = σ i := by
      intro i hi
      simp only [iotaStage]
      rw [← List.map_take, iotaArgs_take, iotaCtorArgs_drop, ← List.map_append,
        show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
          bvars (recNB d + c.fields.length) 0 by
            simpa using VExpr.bvars_append (recNB d) c.fields.length 0]
      exact consList_bvars_map (by omega)
    have hst' := SubstEq.congr_right W fun i hi => (hagree i hi).symm
    obtain ⟨B, hBt⟩ := hr.body' hls hq
    have hI2 := (hm'.lift hΔ hK1).stage hΔ hΓ hBt hst'
    rw [hesσ]
    have hl₀ : xs₀.length = recNB d + c.indices.length := by
      have := Lean4Lean.List.Forall₂.length_eq hxs₀
      simp only [List.length_append, List.length_map, length_bvars, List.length_zip,
        length_idxArgs, hxs, Nat.min_self] at this; omega
    have hbt := Forall₂.take' (recNB d) hxs₀
    rw [List.take_append_of_le_length (by simp),
      List.take_of_length_le (l := (bvars (recNB d) c.fields.length).map fun a => (a, vslot ρ a))
        (by simp)] at hbt
    have hF1 := forall₂_liftOf_le (g := Prod.snd) hΔ hbt (fun p hp => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨i, hi, rfl⟩ := mem_bvars ha
      exact ⟨(hIv _ (by omega)).wf, hK3 _ (by simp only [iotaEs, List.mem_append, List.mem_map]; exact .inl (.inl ⟨_, ha, rfl⟩))⟩)
    rw [List.map_map] at hF1
    have hF2 := hleafX k (by have : K' ≤ k := hk; omega)
    have hF := Forall₂.append' hF1 hF2
    rw [show ((bvars (recNB d) c.fields.length).map ((fun p : VExpr × TShape => p.2) ∘
        fun a => (a, vslot ρ a))) = (bvars (recNB d) c.fields.length).map (vslot ρ) from rfl,
      ← List.map_append, show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
      bvars (recNB d + c.fields.length) 0 by
        simpa using VExpr.bvars_append (recNB d) c.fields.length 0] at hF
    refine hI2.mono_val hΔ fun i _ hlk => ?_
    have hi := hlk.lt
    rw [hΓl] at hi
    have e1 : (xs₀ ++ [(Shape.T (X.2.lift k))]).take (recNB d) = xs₀.take (recNB d) := by
      rw [List.take_append_of_le_length (by omega)]
    have e2 : (xs₀ ++ [(Shape.T (X.2.lift k))]).getLast?.getD TShape.bot =
        Shape.T (X.2.lift k) := by
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    have hsrc : fieldSrc d ls c = none := by simp [fieldSrc, hrel]
    simp only [iotaVal, iotaList, hsrc, fieldVals, e1, e2]
    have := Valuation.ofList_le hF i
    rwa [ofList_bvars_map hi] at this
  · -- the code, replayed along the recursor's telescope
    intro xs' hxs'
    have hxl' : xs'.length = recNB d + c.indices.length + 1 :=
      (Lean4Lean.List.Forall₂.length_eq hxs').trans hesl
    have hpos : ∀ r (h1 : r < (iotaEs d c ls ρ xs X).length) (h2 : r < xs'.length),
        ((iotaEs d c ls ρ xs X)[r]).2.LE Δ xs'[r] := fun r h1 h2 =>
      (Forall₂.getElem' hxs' r h2 h1).le hΔ (hmem _ (List.getElem_mem _)).wf
        (hK3 _ (List.getElem_mem _))
    have hval : ∀ v (hv : v < xs'.length), Valuation.ofList xs' v = xs'[xs'.length - 1 - v] :=
      fun v hv => Valuation.ofList_lt xs' hv
    have hval' : ∀ v r (hv : v < xs'.length) (hr : r < xs'.length), r = xs'.length - 1 - v →
        Valuation.ofList xs' v = xs'[r] := by
      intro v r hv hr e; subst e; exact Valuation.ofList_lt xs' hv
    have hRl : (recArgTys d j Tj ls).length = recNB d + c.indices.length + 1 := by
      rw [recArgTys_split hr.1.nested]; simp [length_recBinders, hlenI]; omega
    rw [hesσ]
    have hargsΔ := hargs.subst hΔ W
    -- the motive's variable
    have hMv : 1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j) <
        (recArgTys d j Tj ls).reverse.length := by simp [hRl, recNB]; omega
    obtain ⟨_, hlkM'⟩ := exists_lookup hMv
    have hf2 : Interp Δ (recArgTys d j Tj ls).reverse
        (.bvar (1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)))
        (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)))
        (Valuation.ofList xs') (ρ (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j))) := by
      refine .bvar hlkM' ?_
      rw [hval _ (by rw [hxl']; simp [recNB] at hMv ⊢; omega)]
      have hpj : d.params.length + j < recNB d := by simp [recNB]; omega
      have := hpos (d.params.length + j) (by rw [hesl]; omega) (by rw [hxl']; omega)
      rw [iotaEs_getElem_bv hxs hpj] at this
      have e1 : ((iotaArgs d c).map (·.instL ls))[d.params.length + j]'(by
          rw [length_iotaArgs']; omega) = .bvar (recNB d - 1 - (d.params.length + j) +
            c.fields.length) := by
        rw [List.getElem_eq_iff]; exact args_getElem?_bv hpj
      simp only [e1, vslot] at this
      rw [show recNB d - 1 - (d.params.length + j) + c.fields.length =
        c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j) by simp [recNB]; omega]
        at this
      have e2 : xs'.length - 1 - (1 + Tj.indices.length + d.allCtors.length +
          (d.allTypes.length - 1 - j)) = d.params.length + j := by
        rw [hxl']; simp [recNB]; omega
      simp only [e2]; exact this
    -- the indices' variables
    have hbv : ∀ i (hi : i < Tj.indices.length),
        (bvars Tj.indices.length 1)[i]'(by simpa using hi) = .bvar (Tj.indices.length - i) := by
      intro i hi
      rw [List.getElem_eq_iff, bvars_getElem? hi]; congr 2; omega
    have hσ₂ : ∀ v (hv : v < recNB d + c.indices.length + 1) {e : VExpr},
        ((iotaArgs d c).map (·.instL ls))[recNB d + c.indices.length - v]? = some e →
        Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)) v = e.subst σ := by
      intro v hv e he
      have hA0 : (iotaArgs d c).length = recNB d + c.indices.length + 1 := by
        simpa using (length_iotaArgs' (d := d) (c := c) (ls := ls))
      rw [consList_lt' _ (by simp only [List.length_map, hA0]; omega), List.getElem_eq_iff,
        List.getElem?_map, List.length_map, length_iotaArgs',
        show recNB d + c.indices.length + 1 - 1 - v = recNB d + c.indices.length - v by omega, he]
      rfl
    have hrep' := hrep (Γ₂ := (recArgTys d j Tj ls).reverse) (bvars Tj.indices.length 1)
      (by simp [hlenI]) hf2
      (fun i h₂ h => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        show Subst.dflt.consList _ _ = _
        refine hσ₂ _ (by omega) ?_
        rw [show recNB d + c.indices.length - (Tj.indices.length - i) = recNB d + i by omega,
          args_getElem?_idx (by omega), List.getElem?_eq_getElem])
      (fun i h₂ h => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        obtain ⟨_, hlk⟩ := exists_lookup (Γ := (recArgTys d j Tj ls).reverse)
          (i := Tj.indices.length - i) (by simp [hRl]; omega)
        refine .bvar hlk ?_
        rw [hval' _ (recNB d + i) (by rw [hxl']; omega) (by rw [hxl']; omega) (by rw [hxl']; omega)]
        have := hpos (recNB d + i) (by rw [hesl]; omega) (by rw [hxl']; omega)
        rw [iotaEs_getElem_idx hxs (by omega)] at this
        exact this)
      (fun i h₂ hD => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        have hr' : recNB d + i < (recArgTys d j Tj ls).length := by rw [hRl]; omega
        have hlk := lookup_tele hr'
        rw [show (recArgTys d j Tj ls).length - 1 - (recNB d + i) = Tj.indices.length - i by
          rw [hRl]; omega] at hlk
        refine ⟨_, VEnv.IsDefEq.bvar hlk, ?_⟩
        have e := subst_liftN_take (L := ((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
          (e := (recArgTys d j Tj ls)[recNB d + i]) (r := recNB d + i)
        rw [show (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).length =
          (recArgTys d j Tj ls).length by rw [hRl, List.length_map, length_iotaArgs']] at e
        rw [e, ← teleEntry_eq hr', recArgTys_teleEntry hr.1.nested hi]
        obtain ⟨hΨ, u', hIs⟩ := idxTy_typed hr hls hi
        rw [← List.map_take, subst_relift hΨ hIs
          (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
            c.fields.length)) i)
          (σ₂ := σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
          (fun v hv => (stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (by omega) v
            (by simp at hv; omega)).symm),
          ← getElem_liftTele_lift' (by simp; omega)]
        obtain ⟨_, hDt⟩ := tele_entry_ctx hctxM (i := i) (by simp; omega)
        exact .refl (hDt.Lsubst hΔ (motive_stage hr hls hlen hq hΔ W hctxM i (by omega))))
    -- the major premise
    have hrK : recNB d + c.indices.length < (recArgTys d j Tj ls).length := by rw [hRl]; omega
    have hlk0 := lookup_tele hrK
    rw [show (recArgTys d j Tj ls).length - 1 - (recNB d + c.indices.length) = 0 by rw [hRl]; omega,
      show (recArgTys d j Tj ls).length - (recNB d + c.indices.length) = 1 by rw [hRl]; omega] at hlk0
    have hX0 : X.LE Δ (Valuation.ofList xs' 0) := by
      rw [hval' 0 (recNB d + c.indices.length) (by rw [hxl']; omega) (by rw [hxl']; omega)
        (by rw [hxl']; omega)]
      have := hpos (recNB d + c.indices.length) (by rw [hesl]; omega) (by rw [hxl']; omega)
      rw [iotaEs_getElem_major hxs] at this; exact this
    have hlab0 : (VExpr.bvar 0).subst
        (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))) =
        (VExpr.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)).subst σ := by
      show Subst.dflt.consList _ 0 = _
      refine hσ₂ 0 (by omega) ?_
      rw [Nat.sub_zero, iotaArgs_eq, List.getElem?_append_right (by simp)]; simp
    have hTy0 : TyEq Δ AG ((((recArgTys d j Tj ls)[recNB d + c.indices.length]).liftN 1).subst
        (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)))) := by
      have e := subst_liftN_take (L := ((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
        (e := (recArgTys d j Tj ls)[recNB d + c.indices.length]) (r := recNB d + c.indices.length)
      rw [show (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).length -
          (recNB d + c.indices.length) = 1 by rw [List.length_map, length_iotaArgs']; omega] at e
      have hag := stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (Nat.le_refl _)
      rw [e, ← teleEntry_eq hrK]
      rw [hlenI] at hag ⊢
      rw [recArgTys_teleEntry_major hr.1.nested, ← List.map_take,
        ← subst_relift' (t := majBase d Tj ls) majBase_closed
          (l₁ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
            c.fields.length)) Tj.indices.length)
          (σ₁ := σ.consList (((idxArgs d c ls).take Tj.indices.length).map (·.subst σ)))
          (fun v hv => hag v hv),
        lift'_consN_skipN, List.take_of_length_le (by simp [hlenI])]
      exact hAG
    unfold recCod
    exact .app hrep' (.bvar hlk0 hX0) (by rw [hlab0]; exact hevG) hle'
      (.of_typed (VEnv.IsDefEq.bvar hlk0) hTy0)
  · rw [hesσ]
    refine ⟨hdty, ?_⟩
    rw [recCod_subst_args hlenI hj]
    have hdf := hr.iota_defeq_at hls hlen hq hlenI hj hΔ W
    rw [subst_appN] at hdf
    exact TShape.Slot.defeq hΔ ⟨hsl.1.lift_subject hΔ hK1, hsl.2⟩ hdf

theorem iota_from {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none)
    (hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true)
    (heta : ¬IsEtaCtor c.name)
    (hty : SoundTy ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
      ((iotaTy d j c).instL ls))
    (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
      TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
    {Δ σ ρ} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))) σ ρ m :=
  iota_fromG hr hls hlen hδ hi hq hcδ hci hrel (.inl heta) hty hBty hAdm h

/-- At a proposition every approximant of a constructor's application is `⊥`. -/
theorem ctorApp_le_bot {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) (hrel : (Univ.mk (d.level.inst ls)).rel = false)
    {args : List VExpr} (hargs : ArgsEq Γ (ctorArgTys d c ls) args args)
    {y : TShape} (hy : Interp Δ Γ (.appN (.const cn ls) args) σ ρ y) : y.2 = .bot := by
  obtain ⟨c₁, ys, -, -, -, hc₁, hle₁⟩ := spine_invI (hc.curriedOut hls hlen _)
    (hc.curriedOut_compat hls hlen _) (hc.tele' hls) hΔ W (ctorConst_base hc hδ hi) _
    (Nat.le_of_eq hargs.1)
    (by rw [hargs.1, List.take_of_length_le (Nat.le_refl _)]; exact hargs) hy
  rw [hargs.1, List.drop_length] at hc₁
  rcases hc₁ with hb | ⟨h, -⟩
  · exact TShape.le_bot hΔ hb hle₁
  · rw [hrel] at h; cases h

/-- **A proof's slot is `⊥`**: at an admissible stage, a variable whose type is typed at a sort
equivalent to `Prop` has the slot `⊥`, by proof irrelevance. -/
theorem Adm.slot_bot_of_prop {Δ Γ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ) {i : Nat} {A : VExpr}
    {u : VLevel} (hlk : Lookup Γ i A) (hT : TypedAt Γ A (.sort u)) (hu : u ≈ .zero) :
    (ρ i).2 = .bot := by
  have hΔ := hAdm.ctx
  obtain ⟨a, ha, hsl⟩ := hAdm.lookupCanon hlk
  obtain ⟨b, hb, htya⟩ := hT hAdm ha
  have hty := hsl.1.hasType
  have hb' : b.LE Δ (.sort .prop) := by have := hb.le_sort; rwa [Univ.sound hu] at this
  rcases TShape.le_prop_cases hb' with hbb | hbb
  · exact hty.bot_r hΔ (htya.bot_r hΔ hbb)
  · exact hty.proofIrrel hΔ (htya.sort_level hbb (k' := 0))

/-- The input the recursor's `i`th index entry takes in `iota_fromP`: the slot of the field
variable it is the first occurrence of, and `x` otherwise. -/
def idxRep (c : VConstructor) (ρ : Valuation) (i : Nat) (x : TShape) : TShape :=
  match c.indices[i]? with
  | some (.bvar v) => if v < c.fields.length ∧ idxOfBVar c.indices v = some i then ρ v else x
  | _ => x

theorem idxRep_cases (c : VConstructor) (ρ : Valuation) (i : Nat) (x : TShape) :
    idxRep c ρ i x = x ∨ ∃ v, v < c.fields.length ∧ idxOfBVar c.indices v = some i ∧
      idxRep c ρ i x = ρ v := by
  unfold idxRep
  split
  · rename_i v _
    by_cases h : v < c.fields.length ∧ idxOfBVar c.indices v = some i
    · exact .inr ⟨v, h.1, h.2, ite_eq_left h⟩
    · exact .inl (ite_eq_right h)
  · exact .inl rfl

theorem idxRep_field {c : VConstructor} {ρ : Valuation} {k i : Nat} (hk : k < c.fields.length)
    (hi : fieldIdx c k = some i) (x : TShape) :
    idxRep c ρ i x = ρ (c.fields.length - 1 - k) := by
  have h := idxOfBVar_spec hi
  unfold idxRep
  rw [h]
  exact ite_eq_left ⟨by omega, hi⟩

theorem TShape.HasType.of_bot {Δ : List VExpr} {m a : TShape} (h : m.2 = .bot)
    (ha : a.HasType Δ .type) : m.HasType Δ a := by
  show HasType Δ ⟨m.1, m.2⟩ _
  rw [h]; exact .bot ha

theorem Valuation.pushList_mono {Δ : List VExpr} {Γ : List VExpr} {ρ : Valuation}
    (hρ : ρ.WF Δ Γ) {Ds : List VExpr} {L L' : List TShape} (hl : L.length = Ds.length)
    (h : List.Forall₂ (TShape.LE Δ) L L') :
    (ρ.pushList L).LE Δ (Ds ++ Γ) (ρ.pushList L') := by
  have hl' : L'.length = L.length := (Lean4Lean.List.Forall₂.length_eq h).symm
  intro i A hlk
  by_cases hi : i < L.length
  · rw [Valuation.pushList_lt _ _ hi, Valuation.pushList_lt _ _ (by omega)]
    simp only [hl']
    exact Forall₂.getElem' h _ _ _
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + L.length := ⟨i - L.length, by omega⟩
    rw [Valuation.pushList_ge, show i' + L.length = i' + L'.length by omega,
      Valuation.pushList_ge]
    have := hlk.lt
    simp only [List.length_append] at this
    obtain ⟨_, hlk'⟩ := exists_lookup (Γ := Γ) (i := i') (by omega)
    exact .refl (hρ hlk')

/-- The semantic typing of an iota rule's left side's arguments along the recursor's telescope,
at the rule's binders and levels: what `tele_inputs` reads. -/
def PropSem (d : VInductDecl) (j : Nat) (Tj : VInductiveType) (c : VConstructor)
    (ls : List VLevel) : Prop :=
  ls.length = d.recUVars →
  (∀ r < (recArgTys d j Tj ls).length, SoundTy ((iotaCtx d c).map (·.instL ls)).reverse
    (((iotaArgs d c).map (·.instL ls)).getD r default)
    ((teleEntry (recArgTys d j Tj ls) r).subst
      (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).take r)))) ∧
  (∀ r < (recArgTys d j Tj ls).length, TypedAt ((iotaCtx d c).map (·.instL ls)).reverse
    ((teleEntry (recArgTys d j Tj ls) r).subst
      (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).take r))) .type) ∧
  (∀ r < (recArgTys d j Tj ls).length,
    (teleEntry (recArgTys d j Tj ls) r).Pinned (teleCtx (recArgTys d j Tj ls) r))

set_option maxHeartbeats 2000000 in
/-- **The iota rule at a proposition instance, from right to left**: the major premise's input
is `⊥`, an index entry of a field takes the field's slot, the other index entries their lowered
inputs, and a proof field's slot is `⊥`. -/
theorem iota_fromP {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none)
    (hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = false)
    (hs : d.allCtors = [(j, c)])
    (hkind : ∀ (k : Nat) (f : VField), c.fields[k]? = some f → FieldKind d Tj ls c k f)
    (hPS : PropSem d j Tj c ls)
    (hPf : ∀ k (f : VField) A, c.fields[k]? = some f →
      f.level.inst (d.recLevels.map (·.inst ls)) ≈ VLevel.zero →
      Lookup ((iotaCtx d c).map (·.instL ls)).reverse (c.fields.length - 1 - k) A →
      ∃ u, u ≈ .zero ∧ TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A (.sort u))
    (hty : SoundTy ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
      ((iotaTy d j c).instL ls))
    (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
      TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
    {Δ σ ρ} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  have hΓ := hr.ctx' hls hq
  have hc := hr.1.ctors hq
  have hlenI : c.indices.length = Tj.indices.length := hc.1.indLen
  have hTj : d.allTypes[j]? = some Tj := by
    exact VInductDecl.allTypes_getElem?_of_types hr.1.ind.type
  have hj : j < d.allTypes.length := (List.getElem?_eq_some_iff.1 hTj).1
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hlenR : (d.recLevels.map (·.inst ls)).length = d.uvars := by
    simp [VInductDecl.recLevels_length]
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hΓl : ((iotaCtx d c).map (·.instL ls)).reverse.length = recNB d + c.fields.length := by
    simp [iotaCtx, hB]; omega
  have hlkv : ∀ v, v < recNB d + c.fields.length →
      ∃ A, Lookup ((iotaCtx d c).map (·.instL ls)).reverse v A :=
    fun v hv => exists_lookup (by rw [hΓl]; exact hv)
  have hIv : ∀ v, v < recNB d + c.fields.length →
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse (.bvar v) σ ρ (ρ v) := by
    intro v hv; obtain ⟨_, hlk⟩ := hlkv v hv; exact .bvar hlk (.refl (hwρ hlk))
  -- saturate the right side's approximant
  obtain ⟨m', a, hm', hle, ha, hsl⟩ := hty hAdm h
  by_cases hb : m'.2.IsBot
  · exact Interp.of_bot (TShape.le_bot hΔ (Shape.WF.eq_bot_of_isBot hm'.wf hb) hle)
  -- the major premise's input: the constructor's shapes are `⊥` at a proposition
  have hcargs := hr.1.ctorArgs hq hls hlen
  have hargs := hr.1.args hq hls hlen
  let X : TShape := TShape.bot
  have hXI : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)) σ ρ X := .bot
  -- the motive's spine
  have hlkM := motive_lookup (d := d) (j := j) (c := c) (ls := ls) hr.1.nested hTj
  obtain ⟨P0, hP0, hsl0⟩ := hAdm.lookupCanon hlkM
  obtain ⟨_, hLt⟩ := Lookup.Ltype hΓ hlkM
  obtain ⟨hctxM, _, hBM⟩ := foralls_tele hΓ hLt
  have ha' := ha
  rw [iotaTy_eq] at ha'
  cases ha' with
  | bot => exact absurd (by rw [hsl.1.hasType.bot_r hΔ rfl]; exact Shape.isBot_bot) hb
  | @app _ _ _ _ _ _ nk gk y a0 Ak hFk hy hev hle' hst =>
  have hWk := motive_stage hr hls hlen hq hΔ W hctxM c.indices.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hWk
  have hDl : (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
      (idxTys d Tj ls)).length = c.indices.length := by simp [hlenI]
  obtain ⟨xl, Gk, Pk, hxll, hxlw, hFG, hGkw, hPkG, hPkI, hdom, hrep⟩ :=
    spine_lower hΔ hctxM hBM hwρ hP0 hsl0.1.forget (fun h => h.le_bvar) (hAdm.wf hlkM)
      (idxArgs d c ls) (by simp [hlenI]) (by rw [length_idxArgs]; exact hWk) hFk
  rw [length_idxArgs] at hxll hPkI
  -- the index entries' inputs: a field's slot at its index, the lowered input elsewhere
  have hidxv : ∀ v i, v < c.fields.length → idxOfBVar c.indices v = some i →
      i < c.indices.length ∧ (idxArgs d c ls)[i]? = some (.bvar v) := by
    intro v i hv hvi
    have hk : c.fields.length - 1 - v < c.fields.length := by omega
    have hfi : fieldIdx c (c.fields.length - 1 - v) = some i := by
      show idxOfBVar c.indices (c.fields.length - 1 - (c.fields.length - 1 - v)) = some i
      rw [show c.fields.length - 1 - (c.fields.length - 1 - v) = v by omega]; exact hvi
    have h1 := iotaArgs_getElem_field (d := d) (ls := ls) hk hfi
    have hil := (List.getElem?_eq_some_iff.1 (idxOfBVar_spec hvi)).1
    rw [args_getElem?_idx hil, show c.fields.length - 1 - (c.fields.length - 1 - v) = v by omega]
      at h1
    exact ⟨hil, h1⟩
  let xr : List TShape := (List.range xl.length).map fun i => idxRep c ρ i (xl.getD i TShape.bot)
  have hxrl : xr.length = c.indices.length := by
    simp only [xr, List.length_map, List.length_range, hxll]
  have hxget : ∀ i (h : i < xr.length), xr[i] = idxRep c ρ i (xl[i]'(by
      simpa only [xr, List.length_map, List.length_range] using h)) := by
    intro i h
    simp only [xr, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  have hxI : ∀ i (h : i < c.indices.length),
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((idxArgs d c ls)[i]'(by simpa using h)) σ ρ
        (xl[i]'(by omega)) := fun i h => by
    obtain ⟨_, _, _, _, h4⟩ := hdom i (by simp; omega) (by omega) (by simp; omega); exact h4
  have hxrle : ∀ i (h : i < xr.length), (xl[i]'(by
      simpa only [xr, List.length_map, List.length_range] using h)).LE Δ xr[i] := by
    intro i h
    rw [hxget]
    rcases idxRep_cases c ρ i (xl[i]'(by
      simpa only [xr, List.length_map, List.length_range] using h)) with he | ⟨v, hv, hvi, he⟩
    · rw [he]; exact .refl (hxlw _ (List.getElem_mem _))
    · rw [he]
      have h4 := hxI i (by simpa [hxrl] using h)
      rw [Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hidxv v i hv hvi).2)] at h4
      exact h4.le_bvar
  have hxrI : ∀ i (h : i < c.indices.length),
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((idxArgs d c ls)[i]'(by simpa using h)) σ ρ
        (xr[i]'(by omega)) := by
    intro i h
    rw [hxget]
    rcases idxRep_cases c ρ i (xl[i]'(by omega)) with he | ⟨v, hv, hvi, he⟩
    · rw [he]; exact hxI i h
    · rw [he, Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hidxv v i hv hvi).2)]
      exact hIv v (by omega)
  -- saturate the inputs along the recursor's telescope
  have hargs0 := hr.1.args hq hls hlen
  have hRl : (recArgTys d j Tj ls).length = recNB d + c.indices.length + 1 := by
    rw [recArgTys_split hr.1.nested]; simp [length_recBinders, hlenI]; omega
  let ys : List TShape := (bvars (recNB d) c.fields.length).map (vslot ρ) ++ xr
  have hysl : ys.length = recNB d + c.indices.length := by simp [ys, hxrl]
  obtain ⟨xs', hxs'l, hxs'I, hyx, hTD⟩ := tele_inputs hAdm (hr.tele' hls) hargs0 (hPS hlen).1
    (hPS hlen).2.1 (hPS hlen).2.2 (recNB d + c.indices.length) (by omega) ys hysl (fun r hr' => by
      rcases Nat.lt_or_ge r (recNB d) with h1 | h1
      · rw [List.getD_eq_getElem?_getD, args_getElem?_bv h1, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h1),
          List.getElem?_map, bvars_getElem? h1]
        exact hIv _ (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, r = recNB d + i := ⟨r - recNB d, by omega⟩
        have hi : i < c.indices.length := by omega
        rw [List.getD_eq_getElem?_getD, args_getElem?_idx hi,
          List.getElem?_eq_getElem (by simpa using hi), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          show recNB d + i - ((bvars (recNB d) c.fields.length).map (vslot ρ)).length = i by simp,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hxrI i hi)
  let xs : List TShape := xs'.drop (recNB d)
  have hxl : xs.length = c.indices.length := by simp [xs, hxs'l]
  have hxs'get : ∀ i (h : i < xs.length), xs[i] = xs'.getD (recNB d + i) TShape.bot := by
    intro i h
    simp only [xs, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show recNB d + i < xs'.length by simp [xs] at h; omega),
      Option.getD_some]
  have hysget : ∀ i (h : i < xr.length), ys.getD (recNB d + i) TShape.bot = xr[i] := by
    intro i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      show recNB d + i - ((bvars (recNB d) c.fields.length).map (vslot ρ)).length = i by simp,
      List.getElem?_eq_getElem h, Option.getD_some]
  have hxrxs : ∀ i (h : i < xs.length), (xr[i]'(by omega)).LE Δ xs[i] := by
    intro i h
    rw [hxs'get, ← hysget i (by omega)]
    have := forall₂_getD (a := TShape.bot) (b := TShape.bot) hyx (recNB d + i) (by omega)
    exact this
  have hxle : ∀ i (h : i < xs.length), (xl[i]'(by
      simpa only [xs, hxl, hxll] using h)).LE Δ xs[i] := by
    intro i h
    exact (hxrle i (by omega)).trans hΔ (hxrxs i h)
  have hxIs : ∀ i (h : i < c.indices.length),
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((idxArgs d c ls)[i]'(by simpa using h)) σ ρ
        (xs[i]'(by omega)) := by
    intro i h
    have := hxs'I (recNB d + i) (by omega)
    rw [List.getD_eq_getElem?_getD, args_getElem?_idx h, List.getElem?_eq_getElem (by simpa using h),
      Option.getD_some] at this
    rw [hxs'get]; exact this
  have hxw : ∀ x ∈ xs, x.WF Δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact (hxIs i (by omega)).wf
  have hfieldLE : ∀ k i (hk : k < c.fields.length), fieldIdx c k = some i →
      ∀ (h : i < xs.length), (ρ (c.fields.length - 1 - k)).LE Δ xs[i] := by
    intro k i hk hfi h
    have := hxrxs i h
    rwa [hxget, idxRep_field hk hfi] at this
  rw [List.drop_eq_nil_of_le (by simp [hlenI]), VExpr.foralls_nil] at hPkI
  obtain ⟨nG, AG, gG, rfl⟩ := named_pi_lam hΔ hPkI hPkG hFG
  have hAG := named_lam_label hΔ hPkI hPkG
  have hwGk : Shape.WF (n := nG+1) Δ (.lam AG gG) := hGkw
  -- the major premise's approximant is below the constructor shape
  have hyX : y.LE Δ X :=
    TShape.bot_le' (ctorApp_le_bot hΔ W hc hcδ hci hlsR hlenR hrel hcargs hy)
  have hevG : TEvaluates Δ gG AG
      ((VExpr.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)).subst σ) X a0 :=
    ((hev.trans hΔ (hFG.lam_decomp hΔ hwGk (.refl hwGk.2.2.1))).retype
      (TShape.LE.lam_dom hFG)).mono_inp hΔ hyX
  have hdty : a.HasType Δ .type := (lookup_sort_typed hΔ hPkI hPkG hevG).mono_l hΔ hle'
  -- the recursor's arguments and their inputs
  have hxs : xs.length = c.indices.length := hxl
  have hesf := iotaEs_fst (d := d) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs
  have hesl : (iotaEs d c ls ρ xs X).length = recNB d + c.indices.length + 1 := by
    have := congrArg List.length hesf
    rw [List.length_map, length_iotaArgs'] at this; exact this
  have hesσ : (iotaEs d c ls ρ xs X).map (·.1.subst σ) =
      ((iotaArgs d c).map (·.instL ls)).map (·.subst σ) := by
    rw [← hesf, List.map_map]; rfl
  let K' := max m'.1 (max 1 (((iotaEs d c ls ρ xs X).map fun p => p.2.1).foldr max 0))
  have hK1 : m'.1 ≤ K' := Nat.le_max_left ..
  have hK2 : 1 ≤ K' := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hK3 : ∀ p ∈ iotaEs d c ls ρ xs X, p.2.1 ≤ K' := fun p hp =>
    Nat.le_trans (le_foldr_max (fun p : VExpr × TShape => p.2.1) hp)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have hlw : (m'.lift K').WF Δ := (Shape.lift_wf hK1).2 hm'.wf
  have hlnb : ¬ (m'.lift K').2.IsBot := fun h => hb ((Shape.lift_isBot hK1).1 h)
  have hmem : ∀ p ∈ iotaEs d c ls ρ xs X,
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse p.1 σ ρ p.2 := by
    intro p hp
    simp only [iotaEs, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨a, ha, rfl⟩ | hp) | rfl
    · obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hIv _ (by omega)
    · obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zip, length_idxArgs, hxs, Nat.min_self] at hr'
      rw [List.getElem_zip]
      exact hxIs r (by omega)
    · exact hXI
  rw [← hesf]
  refine (recApp_interp hΔ W (.inl hr) hδ hi hls hlen (es := iotaEs d c ls ρ xs X)
    (by rw [hesf]; exact hargs) hlw hlnb (fun p hp => ⟨hmem p hp, hK3 p hp⟩) ?_ ?_ ?_ ?_ ?_
    (q := q) (c := c) (fs := ((iotaCtorArgs d c).drop d.params.length).map (·.subst σ))
    (dc := a)).mono hΔ (hle.trans hΔ (TShape.LE.le_lift hΔ hK1 hm'.wf))
  · -- the inputs' codes
    intro r hr'
    rcases Nat.lt_or_ge r (recNB d) with hrN | hrN
    · have := iota_rec_dom hAdm hBty (g := vslot ρ) (fun _ => rfl) hr.1.nested (hr.tele' hls)
        (args := (iotaArgs d c).map (·.instL ls)) rfl (by simpa using hargs.1) r hrN
        (by rw [length_iotaArgs']; omega)
      rw [iotaEs_take_fst hxs, iotaEs_take_snd_bv hxs (Nat.le_of_lt hrN), iotaEs_getElem_bv hxs hrN hr']
      exact this
    rcases Nat.lt_or_ge r (recNB d + c.indices.length) with hrK | hrK
    · obtain ⟨i, rfl⟩ : ∃ i, r = recNB d + i := ⟨r - recNB d, by omega⟩
      have hiK : i < c.indices.length := by omega
      -- the saturated input's code along the recursor's telescope
      obtain ⟨a0, hI0, hty0, hsl0'⟩ := hTD (recNB d + i) (by omega)
      have hlv : List.Forall₂ (TShape.LE Δ) (xs'.take (recNB d + i))
          (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2)) := by
        refine Forall₂.of_getElem' (by simp [hxs'l, hesl]; omega) fun p h1 h2 => ?_
        simp only [List.getElem_take, List.getElem_map]
        rcases Nat.lt_or_ge p (recNB d) with hp | hp
        · have hp2 : p < (iotaEs d c ls ρ xs X).length := by simp [hesl]; omega
          have hp1 : p < xs'.length := by simp [hxs'l]; simp at h1; omega
          rw [iotaEs_getElem_bv hxs hp hp2]
          have := hxs'I p (by omega)
          rw [List.getD_eq_getElem?_getD, args_getElem?_bv hp, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
            Option.getD_some] at this
          have e1 : ((iotaArgs d c).map (·.instL ls))[p]'(by rw [length_iotaArgs']; omega) =
              .bvar (recNB d - 1 - p + c.fields.length) := by
            rw [List.getElem_eq_iff]; exact args_getElem?_bv hp
          rw [e1]
          exact this.le_bvar
        · obtain ⟨i', rfl⟩ : ∃ i', p = recNB d + i' := ⟨p - recNB d, by omega⟩
          have hp1 : recNB d + i' < xs'.length := by simp [hxs'l]; simp at h1; omega
          have hi'K : i' < c.indices.length := by simp at h1; omega
          rw [iotaEs_getElem_idx hxs hi'K (by simp [hesl]; omega)]
          have := hxs'get i' (by simp [hxl]; omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
            Option.getD_some] at this
          rw [← this]
          exact .refl (hxw _ (List.getElem_mem _))
      have hI1 := hI0.mono_val hΔ (fun {v A} hlk => Valuation.ofList_le hlv v)
      rw [← iotaEs_take_fst (ρ := ρ) (X := X) hxs] at hI1 hsl0'
      refine ⟨a0, hI1, hty0, ?_⟩
      rw [iotaEs_getElem_idx hxs hiK hr']
      have e1 : (((iotaArgs d c).map (·.instL ls)).getD (recNB d + i) default) =
          (idxArgs d c ls)[i]'(by simpa using hiK) := by
        rw [List.getD_eq_getElem?_getD, args_getElem?_idx hiK,
          List.getElem?_eq_getElem (by simpa using hiK), Option.getD_some]
      rw [e1, ← hxs'get i (by omega)] at hsl0'
      exact hsl0'
    · obtain rfl : r = recNB d + c.indices.length := by omega
      have hS := argsEq_prefix (hargs.subst hΔ W) (r := recNB d + c.indices.length)
        (by rw [recArgTys_split hr.1.nested]; simp [length_recBinders, hlenI])
      rw [← List.map_take, ← iotaEs_take_fst (ρ := ρ) (X := X) hxs] at hS
      exact iota_major_dom' hr hls hlen hq hΔ W hAdm.wf hxs (X := X) (.inl rfl)
        (fun _ {_ _} hwi => .bot (.ind hwi (fun _ _ _ => Bool.le_true _) (.bot (.sort rfl))))
        (fun _ => Shape.WF.bot_mem)
        (fun _ _ _ _ _ _ _ _ _ => ⟨TShape.bot, .bot, .bot (.sort rfl), .bot_subject rfl (.bot_bot rfl),
          Shape.WF.bot_mem⟩) hS hr'
  · -- the witness
    intro xs' _
    rw [hesσ]
    have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
    have hlenL : (d.recLevels.map (·.inst ls)).length = d.uvars := by
      simp [VInductDecl.recLevels_length]
    have hcI := hr.1.ctors hq
    refine ⟨hq, .inr (.inl ⟨hrel, hs, hkind,
      by simp [iotaCtorArgs, bvars], ?_,
      by rw [List.map_drop]; exact iota_fieldLab (hargs.subst hΔ W) (fun i a ha => by
        simpa using closedN_of_typed (hcI.tele' hlsR) (hcI.index_typed hlsR hlenL ha))⟩)⟩
    have htk : (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length =
        ((iotaCtorArgs d c).map (·.subst σ)).take d.params.length := by
      rw [← List.map_take, iotaArgs_take_params, List.map_take]
    rw [htk, List.map_drop, List.take_append_drop]
    exact (hcargs.subst hΔ W).2.2
  · -- the leaf
    intro xs' hxs'
    have hxs'' := hxs'
    unfold iotaEs at hxs''
    obtain ⟨xs₀, x, rfl, hxs₀, hx⟩ := Forall₂.append_single_inv hxs''
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have : K' ≤ k := hk; omega⟩
    have hagree : ∀ i < ((iotaCtx d c).map (·.instL ls)).reverse.length,
        iotaStage d (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
          (((iotaCtorArgs d c).drop d.params.length).map (·.subst σ)) i = σ i := by
      intro i hi
      simp only [iotaStage]
      rw [← List.map_take, iotaArgs_take, iotaCtorArgs_drop, ← List.map_append,
        show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
          bvars (recNB d + c.fields.length) 0 by
            simpa using VExpr.bvars_append (recNB d) c.fields.length 0]
      exact consList_bvars_map (by omega)
    have hst' := SubstEq.congr_right W fun i hi => (hagree i hi).symm
    obtain ⟨B, hBt⟩ := hr.body' hls hq
    have hI2 := (hm'.lift hΔ hK1).stage hΔ hΓ hBt hst'
    rw [hesσ]
    have hl₀ : xs₀.length = recNB d + c.indices.length := by
      have := Lean4Lean.List.Forall₂.length_eq hxs₀
      simp only [List.length_append, List.length_map, length_bvars, List.length_zip,
        length_idxArgs, hxs, Nat.min_self] at this; omega
    have hbt := Forall₂.take' (recNB d) hxs₀
    rw [List.take_append_of_le_length (by simp),
      List.take_of_length_le (l := (bvars (recNB d) c.fields.length).map fun a => (a, vslot ρ a))
        (by simp)] at hbt
    have hF1 := forall₂_liftOf_le (g := Prod.snd) hΔ hbt (fun p hp => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨i, hi, rfl⟩ := mem_bvars ha
      exact ⟨(hIv _ (by omega)).wf, hK3 _ (by simp only [iotaEs, List.mem_append, List.mem_map]; exact .inl (.inl ⟨_, ha, rfl⟩))⟩)
    rw [List.map_map] at hF1
    rw [show ((bvars (recNB d) c.fields.length).map ((fun p : VExpr × TShape => p.2) ∘
        fun a => (a, vslot ρ a))) = (bvars (recNB d) c.fields.length).map (vslot ρ) from rfl]
      at hF1
    -- the fields' inputs: their slots where they are indices, and `⊥` for proofs
    have hsrc : fieldSrc d ls c = some ((List.range c.fields.length).map (fieldIdx c)) := by
      simp [fieldSrc, hrel]
    have hl₀' : xs₀.length = recNB d + c.indices.length := hl₀
    have hF2 : List.Forall₂ (TShape.LE Δ) ((bvars c.fields.length 0).map (vslot ρ))
        (fieldVals d c.fields.length (fieldSrc d ls c)
          (xs₀ ++ [(Shape.T (X.2.lift (k' + 1)))])) := by
      rw [hsrc]
      simp only [fieldVals, List.map_map]
      refine Forall₂.of_getElem' (by simp [bvars]) fun k h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      have hbk : (bvars c.fields.length 0)[k]'(by simpa [bvars] using h2) =
          .bvar (c.fields.length - 1 - k) :=
        Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (bvars_getElem? h2))
      rw [hbk]
      simp only [vslot]
      have hf : c.fields[k]? = some c.fields[k] := List.getElem?_eq_getElem h2
      cases hfi : fieldIdx c k with
      | none =>
        rcases hkind _ _ hf with hp | ⟨i', u, hi', -⟩
        · obtain ⟨A₀, hlk⟩ := hlkv (c.fields.length - 1 - k) (by omega)
          obtain ⟨u, hu, hT⟩ := hPf _ _ A₀ hf hp hlk
          exact TShape.bot_le' (hAdm.slot_bot_of_prop hlk hT hu)
        · rw [hfi] at hi'; cases hi'
      | some i =>
        simp only [Option.map_some, Option.getD_some]
        have hil := (List.getElem?_eq_some_iff.1 (idxOfBVar_spec hfi)).1
        have hil' : recNB d + i < xs₀.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hil', List.getElem?_eq_getElem hil',
          Option.getD_some]
        have h4 := Forall₂.getElem' hxs₀ (recNB d + i) hil' (by simp [hxs]; omega)
        have e3 : ((bvars (recNB d) c.fields.length).map (fun a => (a, vslot ρ a)) ++
            (idxArgs d c ls).zip xs)[recNB d + i]'(by simp [hxs]; omega) =
            ((idxArgs d c ls)[i]'(by simpa using hil), xs[i]'(by omega)) := by
          rw [List.getElem_append_right (by simp)]
          simp
        rw [e3] at h4
        have h5 := h4.le hΔ (hxw _ (List.getElem_mem _)) (by
          exact hK3 ((idxArgs d c ls)[i]'(by simpa using hil), xs[i]'(by omega)) (by
            simp only [iotaEs, List.mem_append]
            exact .inl (.inr (List.mem_iff_getElem.2 ⟨i, by simp [hxs]; omega, by simp⟩))))
        exact (hfieldLE k i h2 hfi (by omega)).trans hΔ h5
    have hF := Forall₂.append' hF1 hF2
    rw [← List.map_append, show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
      bvars (recNB d + c.fields.length) 0 by
        simpa using VExpr.bvars_append (recNB d) c.fields.length 0] at hF
    refine hI2.mono_val hΔ fun i _ hlk => ?_
    have hi := hlk.lt
    rw [hΓl] at hi
    have e1 : (xs₀ ++ [(Shape.T (X.2.lift (k' + 1)))]).take (recNB d) = xs₀.take (recNB d) := by
      rw [List.take_append_of_le_length (by omega)]
    simp only [iotaVal, iotaList, e1]
    have := Valuation.ofList_le hF i
    rwa [ofList_bvars_map hi] at this
  · -- the code, replayed along the recursor's telescope
    intro xs' hxs'
    have hxl' : xs'.length = recNB d + c.indices.length + 1 :=
      (Lean4Lean.List.Forall₂.length_eq hxs').trans hesl
    have hpos : ∀ r (h1 : r < (iotaEs d c ls ρ xs X).length) (h2 : r < xs'.length),
        ((iotaEs d c ls ρ xs X)[r]).2.LE Δ xs'[r] := fun r h1 h2 =>
      (Forall₂.getElem' hxs' r h2 h1).le hΔ (hmem _ (List.getElem_mem _)).wf
        (hK3 _ (List.getElem_mem _))
    have hval : ∀ v (hv : v < xs'.length), Valuation.ofList xs' v = xs'[xs'.length - 1 - v] :=
      fun v hv => Valuation.ofList_lt xs' hv
    have hval' : ∀ v r (hv : v < xs'.length) (hr : r < xs'.length), r = xs'.length - 1 - v →
        Valuation.ofList xs' v = xs'[r] := by
      intro v r hv hr e; subst e; exact Valuation.ofList_lt xs' hv
    have hRl : (recArgTys d j Tj ls).length = recNB d + c.indices.length + 1 := by
      rw [recArgTys_split hr.1.nested]; simp [length_recBinders, hlenI]; omega
    rw [hesσ]
    have hargsΔ := hargs.subst hΔ W
    -- the motive's variable
    have hMv : 1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j) <
        (recArgTys d j Tj ls).reverse.length := by simp [hRl, recNB]; omega
    obtain ⟨_, hlkM'⟩ := exists_lookup hMv
    have hf2 : Interp Δ (recArgTys d j Tj ls).reverse
        (.bvar (1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)))
        (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)))
        (Valuation.ofList xs') (ρ (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j))) := by
      refine .bvar hlkM' ?_
      rw [hval _ (by rw [hxl']; simp [recNB] at hMv ⊢; omega)]
      have hpj : d.params.length + j < recNB d := by simp [recNB]; omega
      have := hpos (d.params.length + j) (by rw [hesl]; omega) (by rw [hxl']; omega)
      rw [iotaEs_getElem_bv hxs hpj] at this
      have e1 : ((iotaArgs d c).map (·.instL ls))[d.params.length + j]'(by
          rw [length_iotaArgs']; omega) = .bvar (recNB d - 1 - (d.params.length + j) +
            c.fields.length) := by
        rw [List.getElem_eq_iff]; exact args_getElem?_bv hpj
      simp only [e1, vslot] at this
      rw [show recNB d - 1 - (d.params.length + j) + c.fields.length =
        c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j) by simp [recNB]; omega]
        at this
      have e2 : xs'.length - 1 - (1 + Tj.indices.length + d.allCtors.length +
          (d.allTypes.length - 1 - j)) = d.params.length + j := by
        rw [hxl']; simp [recNB]; omega
      simp only [e2]; exact this
    -- the indices' variables
    have hbv : ∀ i (hi : i < Tj.indices.length),
        (bvars Tj.indices.length 1)[i]'(by simpa using hi) = .bvar (Tj.indices.length - i) := by
      intro i hi
      rw [List.getElem_eq_iff, bvars_getElem? hi]; congr 2; omega
    have hσ₂ : ∀ v (hv : v < recNB d + c.indices.length + 1) {e : VExpr},
        ((iotaArgs d c).map (·.instL ls))[recNB d + c.indices.length - v]? = some e →
        Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)) v = e.subst σ := by
      intro v hv e he
      have hA0 : (iotaArgs d c).length = recNB d + c.indices.length + 1 := by
        simpa using (length_iotaArgs' (d := d) (c := c) (ls := ls))
      rw [consList_lt' _ (by simp only [List.length_map, hA0]; omega), List.getElem_eq_iff,
        List.getElem?_map, List.length_map, length_iotaArgs',
        show recNB d + c.indices.length + 1 - 1 - v = recNB d + c.indices.length - v by omega, he]
      rfl
    have hrep' := hrep (Γ₂ := (recArgTys d j Tj ls).reverse) (bvars Tj.indices.length 1)
      (by simp [hlenI]) hf2
      (fun i h₂ h => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        show Subst.dflt.consList _ _ = _
        refine hσ₂ _ (by omega) ?_
        rw [show recNB d + c.indices.length - (Tj.indices.length - i) = recNB d + i by omega,
          args_getElem?_idx (by omega), List.getElem?_eq_getElem])
      (fun i h₂ h => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        obtain ⟨_, hlk⟩ := exists_lookup (Γ := (recArgTys d j Tj ls).reverse)
          (i := Tj.indices.length - i) (by simp [hRl]; omega)
        refine .bvar hlk ?_
        rw [hval' _ (recNB d + i) (by rw [hxl']; omega) (by rw [hxl']; omega) (by rw [hxl']; omega)]
        have := hpos (recNB d + i) (by rw [hesl]; omega) (by rw [hxl']; omega)
        rw [iotaEs_getElem_idx hxs (by omega)] at this
        exact (hxle i (by omega)).trans hΔ this)
      (fun i h₂ hD => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        have hr' : recNB d + i < (recArgTys d j Tj ls).length := by rw [hRl]; omega
        have hlk := lookup_tele hr'
        rw [show (recArgTys d j Tj ls).length - 1 - (recNB d + i) = Tj.indices.length - i by
          rw [hRl]; omega] at hlk
        refine ⟨_, VEnv.IsDefEq.bvar hlk, ?_⟩
        have e := subst_liftN_take (L := ((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
          (e := (recArgTys d j Tj ls)[recNB d + i]) (r := recNB d + i)
        rw [show (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).length =
          (recArgTys d j Tj ls).length by rw [hRl, List.length_map, length_iotaArgs']] at e
        rw [e, ← teleEntry_eq hr', recArgTys_teleEntry hr.1.nested hi]
        obtain ⟨hΨ, u', hIs⟩ := idxTy_typed hr hls hi
        rw [← List.map_take, subst_relift hΨ hIs
          (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
            c.fields.length)) i)
          (σ₂ := σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
          (fun v hv => (stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (by omega) v
            (by simp at hv; omega)).symm),
          ← getElem_liftTele_lift' (by simp; omega)]
        obtain ⟨_, hDt⟩ := tele_entry_ctx hctxM (i := i) (by simp; omega)
        exact .refl (hDt.Lsubst hΔ (motive_stage hr hls hlen hq hΔ W hctxM i (by omega))))
    -- the major premise
    have hrK : recNB d + c.indices.length < (recArgTys d j Tj ls).length := by rw [hRl]; omega
    have hlk0 := lookup_tele hrK
    rw [show (recArgTys d j Tj ls).length - 1 - (recNB d + c.indices.length) = 0 by rw [hRl]; omega,
      show (recArgTys d j Tj ls).length - (recNB d + c.indices.length) = 1 by rw [hRl]; omega] at hlk0
    have hX0 : X.LE Δ (Valuation.ofList xs' 0) := by
      rw [hval' 0 (recNB d + c.indices.length) (by rw [hxl']; omega) (by rw [hxl']; omega)
        (by rw [hxl']; omega)]
      have := hpos (recNB d + c.indices.length) (by rw [hesl]; omega) (by rw [hxl']; omega)
      rw [iotaEs_getElem_major hxs] at this; exact this
    have hlab0 : (VExpr.bvar 0).subst
        (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))) =
        (VExpr.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)).subst σ := by
      show Subst.dflt.consList _ 0 = _
      refine hσ₂ 0 (by omega) ?_
      rw [Nat.sub_zero, iotaArgs_eq, List.getElem?_append_right (by simp)]; simp
    have hTy0 : TyEq Δ AG ((((recArgTys d j Tj ls)[recNB d + c.indices.length]).liftN 1).subst
        (Subst.dflt.consList (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)))) := by
      have e := subst_liftN_take (L := ((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
        (e := (recArgTys d j Tj ls)[recNB d + c.indices.length]) (r := recNB d + c.indices.length)
      rw [show (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).length -
          (recNB d + c.indices.length) = 1 by rw [List.length_map, length_iotaArgs']; omega] at e
      have hag := stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (Nat.le_refl _)
      rw [e, ← teleEntry_eq hrK]
      rw [hlenI] at hag ⊢
      rw [recArgTys_teleEntry_major hr.1.nested, ← List.map_take,
        ← subst_relift' (t := majBase d Tj ls) majBase_closed
          (l₁ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
            c.fields.length)) Tj.indices.length)
          (σ₁ := σ.consList (((idxArgs d c ls).take Tj.indices.length).map (·.subst σ)))
          (fun v hv => hag v hv),
        lift'_consN_skipN, List.take_of_length_le (by simp [hlenI])]
      exact hAG
    unfold recCod
    exact .app hrep' (.bvar hlk0 hX0) (by rw [hlab0]; exact hevG) hle'
      (.of_typed (VEnv.IsDefEq.bvar hlk0) hTy0)
  · rw [hesσ]
    refine ⟨hdty, ?_⟩
    rw [recCod_subst_args hlenI hj]
    have hdf := hr.iota_defeq_at hls hlen hq hlenI hj hΔ W
    rw [subst_appN] at hdf
    exact TShape.Slot.defeq hΔ ⟨hsl.1.lift_subject hΔ hK1, hsl.2⟩ hdf

/-! ## Soundness -/

/-- Every variable's type is a type at every admissible stage. -/
def CtxTypedAt (Γ : List VExpr) : Prop := ∀ i A, Lookup Γ i A → TypedAt Γ A .type


theorem CtxTypedAt.cons {Γ : List VExpr} {A : VExpr} {u : VLevel} (hΓ : ⊢ Γ)
    (hA : Γ ⊢ A : .sort u) (hAt : TypedAt Γ A .type) (h : CtxTypedAt Γ) :
    CtxTypedAt (A :: Γ) := by
  intro i B hlk
  cases hlk with
  | zero =>
    have := hAt.weak' hΓ hA (.skip (A := A) .refl)
    rwa [← lift_eq_lift'] at this
  | succ hlk =>
    obtain ⟨_, hB⟩ := Lookup.Ltype hΓ hlk
    have := (h _ _ hlk).weak' hΓ hB (.skip (A := A) .refl)
    rwa [← lift_eq_lift'] at this


theorem CtxTypedAt.lams : ∀ (Bs : List VExpr) {Γ : List VExpr} {b : VExpr},
    ⊢ (Bs.reverse ++ Γ) → CtxTypedAt Γ → (VExpr.lams Bs b).Pinned Γ →
    CtxTypedAt (Bs.reverse ++ Γ)
  | [], _, _, _, h, _ => by simpa using h
  | A :: Bs, Γ, b, hctx, h, hP => by
    obtain ⟨hAt, -, hP'⟩ := hP
    have hctx' : ⊢ (Bs.reverse ++ (A :: Γ)) := by simpa using hctx
    obtain ⟨hΓ, u, hA⟩ : ⊢ (A :: Γ) := onCtx_append_right hctx'
    have := CtxTypedAt.lams Bs hctx' (h.cons hΓ hA hAt.1) hP'
    simpa using this


/-- Every variable's type is typed at a sort, at every admissible stage. -/
def CtxSortAt (Γ : List VExpr) : Prop :=
  ∀ i A, Lookup Γ i A → ∃ u, Γ ⊢ A : .sort u ∧ TypedAt Γ A (.sort u)

theorem CtxSortAt.cons {Γ : List VExpr} {A : VExpr} (hΓ : ⊢ Γ) (hAt : IsTypeAt Γ A)
    (h : CtxSortAt Γ) : CtxSortAt (A :: Γ) := by
  intro i B hlk
  cases hlk with
  | zero =>
    obtain ⟨u, hu, ht⟩ := hAt.2.2
    have h1 := ht.weak' hΓ hu (.skip (A := A) .refl)
    have h2 := hu.weak' henv (.skip (A := A) .refl)
    rw [← lift_eq_lift'] at h1 h2
    exact ⟨u, h2, h1⟩
  | succ hlk =>
    obtain ⟨u, hu, ht⟩ := h _ _ hlk
    have h1 := ht.weak' hΓ hu (.skip (A := A) .refl)
    have h2 := hu.weak' henv (.skip (A := A) .refl)
    rw [← lift_eq_lift'] at h1 h2
    exact ⟨u, h2, h1⟩

theorem CtxSortAt.lams : ∀ (Bs : List VExpr) {Γ : List VExpr} {b : VExpr},
    ⊢ (Bs.reverse ++ Γ) → CtxSortAt Γ → (VExpr.lams Bs b).Pinned Γ →
    CtxSortAt (Bs.reverse ++ Γ)
  | [], _, _, _, h, _ => by simpa using h
  | A :: Bs, Γ, b, hctx, h, hP => by
    obtain ⟨hAt, -, hP'⟩ := hP
    have hctx' : ⊢ (Bs.reverse ++ (A :: Γ)) := by simpa using hctx
    obtain ⟨hΓ, -⟩ : ⊢ (A :: Γ) := onCtx_append_right hctx'
    have := CtxSortAt.lams Bs hctx' (h.cons hΓ hAt) hP'
    simpa using this

/-- The proposition-instance class: the block's one constructor has fields that are proofs, or
indices at the index's type (`FieldKind`), at the constructor's levels; the left side's arguments
are semantically typed along the recursor's telescope (`PropSem`); the proofs' types are typed at
a sort `≈ zero` in the iota rule's context. -/
def PropIotaClass (d : VInductDecl) (j : Nat) (Tj : VInductiveType) (ls : List VLevel)
    (c : VConstructor) : Prop :=
  (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = false ∧ d.allCtors = [(j, c)] ∧
    (∀ (k : Nat) (f : VField), c.fields[k]? = some f → FieldKind d Tj ls c k f) ∧
    PropSem d j Tj c ls ∧
    ∀ k (f : VField) A, c.fields[k]? = some f →
      f.level.inst (d.recLevels.map (·.inst ls)) ≈ VLevel.zero →
      Lookup ((iotaCtx d c).map (·.instL ls)).reverse (c.fields.length - 1 - k) A →
      ∃ u, u ≈ .zero ∧ TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A (.sort u)

/-- **The iota rule of a large-eliminating recursor is sound**, under its binders by `iota_to` and
`iota_from`, given the right side's semantic typing and the clause conditions of both sides. -/
theorem iota_soundEq {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none)
    (hcase : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧
        (¬IsEtaCtor c.name ∨ IsEtaCtor c.name ∧ HeadProjAllowed d Tj ls c) ∨
      PropIotaClass d j Tj ls c)
    (hpL : (VExpr.lams ((iotaCtx d c).map (·.instL ls))
      (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls)))).Pinned [])
    (hpR : (VExpr.lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls)).Pinned [])
    (htyR : SoundTy [] (.lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls))
      (.foralls ((iotaCtx d c).map (·.instL ls)) ((iotaTy d j c).instL ls))) :
    SoundEq [] (.lams ((iotaCtx d c).map (·.instL ls))
        (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))))
      (.lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls)) := by
  have hctx := hr.ctx' hls hq
  have hctx' : ⊢ (((iotaCtx d c).map (·.instL ls)).reverse ++ []) := by simpa using hctx
  have hbody : ((iotaCtx d c).map (·.instL ls)).reverse ⊢ (iotaBody d q c).instL ls :
      (iotaTy d j c).instL ls := by
    have := (hr.1.bodyTy hq).instL hls
    rwa [List.map_reverse] at this
  obtain ⟨_, hT⟩ := hbody.LisType hctx
  have hty := SoundTy.lams_inv _ hctx' (by simpa using hbody) (by simpa using hT) hpR htyR
  rw [List.append_nil] at hty
  have hBty := CtxTypedAt.lams _ hctx' (fun _ _ h => nomatch h) hpR
  rw [List.append_nil] at hBty
  refine sound_lams_eq _ hctx' hpL fun Δ σ ρ hAdm m => ?_
  rw [List.append_nil] at hAdm ⊢
  refine ⟨iota_to hr hls hlen hδ hi hq hcδ hci hAdm, ?_⟩
  rcases hcase with ⟨hrel, heta⟩ | ⟨hrel, hs, hprop, hPS, hsort⟩
  · exact iota_fromG hr hls hlen hδ hi hq hcδ hci hrel heta hty (hBty _ _) hAdm
  · exact iota_fromP hr hls hlen hδ hi hq hcδ hci hrel hs hprop hPS hsort hty (hBty _ _) hAdm

end Lean4Lean.Labelled
