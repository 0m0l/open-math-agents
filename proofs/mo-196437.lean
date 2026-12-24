import OMAStatements.S_mo_196437

namespace OMA.P_mo_196437

open unitInterval OMA.S_mo_196437

private def endpoints : C(Bool, I) :=
  ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩

private theorem endpointsCofibration : Cofibration false endpoints := by
  intro Y _ u h h₀ hb
  let right : Path (u 1) (h (1, true)) :=
    ⟨⟨fun t => h (t, true),
      h.continuous.comp (continuous_id.prodMk continuous_const)⟩, h₀ true, rfl⟩
  let p := (Path.id.map u.continuous).trans right
  let s : I × I → I := fun z =>
    ⟨((z.2 : ℝ) + (z.1 : ℝ) * (z.2 : ℝ)) / 2, by
      constructor
      · have hp := mul_nonneg z.1.2.1 z.2.2.1
        linarith [z.2.2.1]
      · have hp := mul_le_of_le_one_left z.2.2.1 z.1.2.2
        linarith [z.2.2.2]⟩
  have hs : Continuous s := by
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨⟨fun z => p (s z), p.continuous.comp hs⟩, ?_, ?_⟩
  · intro x
    change p (s (0, x)) = u x
    rw [show s (0, x) = ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩ by
      apply Subtype.ext
      simp [s]]
    simp only [p, Path.trans_apply]
    rw [dif_pos (by linarith [x.2.2])]
    change u ⟨2 * ((x : ℝ) / 2), _⟩ = u x
    congr 1
    apply Subtype.ext
    change 2 * ((x : ℝ) / 2) = (x : ℝ)
    ring
  · intro t a
    cases a
    · change p (s (t, 0)) = h (t, false)
      have hz : s (t, 0) = 0 := by
        apply Subtype.ext
        simp [s]
      rw [hz, p.source]
      exact (hb t).symm
    · change p (s (t, 1)) = h (t, true)
      by_cases ht : t = 0
      · subst t
        have hm : s (0, 1) = ⟨1 / 2, by norm_num⟩ := by
          apply Subtype.ext
          simp [s]
        rw [hm]
        simp only [p, Path.trans_apply]
        rw [dif_pos (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)]
        change u ⟨2 * (1 / 2 : ℝ), _⟩ = h (0, true)
        rw [h₀ true]
        congr 1
        apply Subtype.ext
        norm_num [endpoints]
      · have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (by
          intro he
          exact ht (Subtype.ext he.symm))
        simp only [p, Path.trans_apply]
        rw [dif_neg (by change ¬ ((1 + (t : ℝ) * 1) / 2 ≤ 1 / 2); linarith)]
        change h (⟨2 * ((1 + (t : ℝ) * 1) / 2) - 1, _⟩, true) = h (t, true)
        congr 2
        apply Subtype.ext
        change 2 * ((1 + (t : ℝ) * 1) / 2) - 1 = (t : ℝ)
        ring

private abbrev Source := Cone false endpoints
private abbrev Target := Collapse false endpoints
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev q := quotient false endpoints

private def circleProjection : ℝ → Circle := fun x => ↑x

private def toCircle : C(Target, Circle) := by
  have respects : ∀ x y : I, CollapseRel false endpoints x y →
      circleProjection x = circleProjection y := by
    rintro _ _ ⟨a, rfl, rfl⟩
    cases a
    · rfl
    · exact AddCircle.coe_period (p := (1 : ℝ))
  exact ⟨Quot.lift (fun x : I => circleProjection x) respects,
    continuous_quot_lift respects
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)⟩

private def conePath : Path (incl false endpoints 1) (incl false endpoints 0) where
  toFun t := cyl false endpoints t true
  continuous_toFun := continuous_quot_mk.comp
    (continuous_inr.comp (continuous_id.prodMk continuous_const))
  source' := Quot.sound (ConeRel.attach true)
  target' := Quot.sound (ConeRel.tip true)

private def intervalPath : Path (incl false endpoints 0) (incl false endpoints 1) where
  toFun := incl false endpoints
  continuous_toFun := continuous_quot_mk.comp continuous_inl
  source' := rfl
  target' := rfl

private noncomputable def testLoop : Path (incl false endpoints 0) (incl false endpoints 0) :=
  intervalPath.trans conePath

private def constF : C(Bool, Bool) := .const _ false
private def constG : C(I, I) := .const _ 0

private abbrev SquareHomotopy :=
  BasedHomotopy false (constG ∘ endpoints) (endpoints ∘ constF)

private def constantSquare : SquareHomotopy where
  toContinuousMap := .const _ 0
  at_zero _ := rfl
  at_one _ := rfl
  at_base _ := rfl

private def windingSuspension : BasedHomotopy false (fun _ => q 0) (fun _ => q 0) where
  toContinuousMap :=
    ⟨fun z => if z.2 then q z.1 else q 0, by
      rw [continuous_prod_of_discrete_right]
      intro a
      cases a
      · exact continuous_const
      · exact q.continuous⟩
  at_zero a := by cases a <;> rfl
  at_one a := by
    cases a
    · rfl
    · exact Quot.sound ⟨true, rfl, rfl⟩
  at_base _ := rfl

private def liftTrack (K : SquareHomotopy) : Path (0 : ℝ) 0 where
  toFun t := (K.toContinuousMap (t, true) : ℝ)
  continuous_toFun := continuous_subtype_val.comp
    (K.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const))
  source' := congrArg Subtype.val (K.at_zero true)
  target' := congrArg Subtype.val (K.at_one true)

private def liftUnit : Path (0 : ℝ) 1 where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

private noncomputable def liftWhisker (K : SquareHomotopy) : Path (0 : ℝ) 0 :=
  (liftTrack K).trans (Path.refl 0)

private noncomputable def liftAction (K : SquareHomotopy) : Path (0 : ℝ) 1 :=
  (Path.refl 0).trans ((liftWhisker K).trans liftUnit)

private theorem trans_agrees {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
    {a b c : U} {d e f : V}
    {p₁ : Path a b} {p₂ : Path b c} {q₁ : Path d e} {q₂ : Path e f}
    {F : U → W} {G : V → W}
    (h₁ : ∀ t, F (p₁ t) = G (q₁ t)) (h₂ : ∀ t, F (p₂ t) = G (q₂ t))
    (t : I) : F ((p₁.trans p₂) t) = G ((q₁.trans q₂) t) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

private theorem liftWhisker_agrees (K : SquareHomotopy) (t : I) :
    circleProjection (liftWhisker K t) = toCircle (whiskerPath K true t) := by
  unfold liftWhisker whiskerPath
  apply trans_agrees (F := circleProjection) (G := toCircle) _ _ t
  · intro s
    rfl
  · intro s
    rfl

private theorem constant_whisker (t : I) :
    whiskerPath constantSquare true t = q 0 := by
  simp only [whiskerPath, Path.trans_apply]
  split_ifs <;> rfl

private theorem liftAction_agrees (K : SquareHomotopy) (L : C(I × Source, Target))
    (hx : ∀ x, L (1, incl false endpoints x) = q 0)
    (hc : ∀ t a, L (1, cyl false endpoints t a) =
      ((whiskerPath K a).trans (suspensionPath windingSuspension a)) t)
    (t : I) : circleProjection (liftAction K t) = toCircle (L (1, testLoop t)) := by
  unfold liftAction testLoop
  apply trans_agrees (F := circleProjection) (G := fun z => toCircle (L (1, z))) _ _ t
  · intro s
    change circleProjection 0 = toCircle (L (1, incl false endpoints s))
    rw [hx]
    rfl
  · intro s
    change _ = toCircle (L (1, cyl false endpoints s true))
    rw [hc]
    apply trans_agrees (F := circleProjection) (G := toCircle) _ _ s
    · exact liftWhisker_agrees K
    · intro u
      rfl

private theorem noWhiskerAction (K : SquareHomotopy) (L : C(I × Source, Target))
    (hb : ∀ t, L (t, incl false endpoints 0) = q 0)
    (hx₀ : ∀ x, L (0, incl false endpoints x) = q 0)
    (hc₀ : ∀ t a, L (0, cyl false endpoints t a) = whiskerPath constantSquare a t)
    (hx₁ : ∀ x, L (1, incl false endpoints x) = q 0)
    (hc₁ : ∀ t a, L (1, cyl false endpoints t a) =
      ((whiskerPath K a).trans (suspensionPath windingSuspension a)) t) : False := by
  let start : C(I, ℝ) := .const _ 0
  let finish : C(I, ℝ) := (liftAction K).toContinuousMap
  let mapCircle : C(ℝ, Circle) := ⟨circleProjection, AddCircle.continuous_mk' (1 : ℝ)⟩
  let F : (mapCircle.comp start).HomotopyRel (mapCircle.comp finish) {(0 : I), 1} :=
    { toContinuousMap := ⟨fun z => toCircle (L (z.1, testLoop z.2)),
        toCircle.continuous.comp (L.continuous.comp
          (continuous_fst.prodMk (testLoop.continuous.comp continuous_snd)))⟩
      map_zero_left := by
        intro t
        change toCircle (L (0, testLoop t)) = circleProjection 0
        unfold testLoop
        rw [Path.trans_apply]
        split_ifs
        · rw [show intervalPath _ = incl false endpoints _ by rfl, hx₀]
          rfl
        · rw [show conePath _ = cyl false endpoints _ true by rfl, hc₀, constant_whisker]
          rfl
      map_one_left := fun t => (liftAction_agrees K L hx₁ hc₁ t).symm
      prop' := by
        intro t s hs
        rcases hs with hs | hs
        · obtain rfl : s = 0 := hs
          change toCircle (L (t, testLoop 0)) = circleProjection 0
          rw [testLoop.source, hb]
          rfl
        · obtain rfl : s = 1 := hs
          change toCircle (L (t, testLoop 1)) = circleProjection 0
          rw [testLoop.target, hb]
          rfl }
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have lifted := cov.liftHomotopyRel F
    ⟨0, Or.inl rfl, (liftAction K).source.symm⟩ rfl rfl
  have he := (lifted.eq_fst 1 (Or.inr rfl)).symm.trans (lifted.eq_snd 1 (Or.inr rfl))
  change (0 : ℝ) = liftAction K 1 at he
  rw [(liftAction K).target] at he
  exact zero_ne_one he

end OMA.P_mo_196437

open OMA.P_mo_196437 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196437.main) := by
  intro h
  obtain ⟨K, L, hb, hx₀, hc₀, hx₁, hc₁⟩ := h false false endpoints endpoints constF constG
    endpointsCofibration endpointsCofibration rfl rfl constantSquare windingSuspension
  exact noWhiskerAction K L hb hx₀ hc₀ hx₁ hc₁
