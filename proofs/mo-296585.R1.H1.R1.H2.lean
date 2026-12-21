import OMAReductions.R_mo_296585_R1_H1_R1

open Metric Set

theorem OMA.solution : OMA.R_mo_296585_R1_H1_R1.H2 := by
  intro f hf fixed
  by_contra! hnonzero
  let D := closedBall (0 : ℂ) 1
  have : ContractibleSpace D := Metric.contractibleSpace_closedBall zero_le_one
  have : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let onCircle (t : ℝ) : D :=
    ⟨(Circle.exp t : ℂ), sphere_subset_closedBall (Circle.exp t).property⟩
  have contCircle : Continuous onCircle := by
    change Continuous (fun t : ℝ => (⟨(Circle.exp t : ℂ), _⟩ : D))
    exact (continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _
  let F : C(D, ℂ) := ⟨fun z => f (z : ℂ), hf.comp continuous_subtype_val⟩
  have Fcircle (t : ℝ) : F (onCircle t) = (Circle.exp t : ℂ) := fixed (Circle.exp t)
  have liftAtBase : Complex.exp (0 : ℂ) = F (onCircle 0) := by
    rw [Fcircle]
    simp
  obtain ⟨L, ⟨base, lifts⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    liftAtBase (fun z => hnonzero z z.property)
  let loop : C(ℝ, ℂ) := ⟨fun t => Complex.exp ((t : ℂ) * Complex.I), by fun_prop⟩
  obtain ⟨other, _, lift_unique⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    loop (a₀ := (0 : ℝ)) (e₀ := (0 : ℂ)) (by simp [loop]) (fun t => Complex.exp_ne_zero _)
  let p : C(ℝ, ℂ) := L.comp ⟨onCircle, contCircle⟩
  let q : C(ℝ, ℂ) := ⟨fun t => (t : ℂ) * Complex.I, by fun_prop⟩
  have hp : p 0 = 0 ∧ Complex.exp ∘ p = loop := by
    refine ⟨base, funext fun t => ?_⟩
    change Complex.exp (L (onCircle t)) = Complex.exp ((t : ℂ) * Complex.I)
    rw [show Complex.exp (L (onCircle t)) = F (onCircle t) from congrFun lifts (onCircle t)]
    rw [Fcircle, Circle.coe_exp]
  have hq : q 0 = 0 ∧ Complex.exp ∘ q = loop := ⟨by simp [q], rfl⟩
  have eq : p = q := (lift_unique p hp).trans (lift_unique q hq).symm
  have circleClose : onCircle (2 * Real.pi) = onCircle 0 := by
    apply Subtype.ext
    simp [onCircle]
  have loopClose : p (2 * Real.pi) = p 0 := congrArg L circleClose
  rw [eq] at loopClose
  change ((↑(2 * Real.pi) : ℂ) * Complex.I) = (↑(0 : ℝ) : ℂ) * Complex.I at loopClose
  simp only [Complex.ofReal_zero, zero_mul] at loopClose
  have twoPi : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr twoPi) Complex.I_ne_zero) loopClose
