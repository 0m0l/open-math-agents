import OMAStatements.S_mo_418215

open MeasureTheory Metric Set
theorem OMA.solution : type_of% @OMA.S_mo_418215.main := by
  intro d _ A hA _ ε r hr hre f hf
  let D := thickening ε A \ A
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (dist p.1 p.2)) := hf.measurable.comp measurable_dist
  rw [lintegral_lintegral_swap (f := fun x y => f (dist x y)) hm.aemeasurable]
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hA
  intro y hy
  have heq : volume (ball (0 : EuclideanSpace ℝ (Fin d)) r) = volume (ball y r) := by
    simp only [Measure.addHaar_ball_of_pos _ _ hr]
  rw [heq]
  calc
    f r * (volume (ball y r) - volume A) ≤ f r * volume (ball y r \ A) :=
      mul_le_mul_right le_measure_sdiff _
    _ = ∫⁻ _ in ball y r \ A, f r := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in ball y r \ A, f (dist x y) := by
      apply setLIntegral_mono' (measurableSet_ball.diff hA)
      intro x hx
      exact hf (mem_ball.mp hx.1).le
    _ ≤ ∫⁻ x in D, f (dist x y) := by
      apply lintegral_mono_set
      intro x hx
      exact ⟨mem_thickening_iff.mpr ⟨y, hy, (mem_ball.mp hx.1).trans_le hre⟩, hx.2⟩

