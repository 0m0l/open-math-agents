import OMAStatements.S_mo_389711
import Mathlib

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_389711.main := by
  intro p ⟨f, _, _, hf⟩
  have h1 := hf (ball 0 1) measurableSet_ball subset_rfl
  have h2 : volume (f '' ball 0 1) ≤ volume (Set.univ : Set (AddCircle (1:ℝ) × AddCircle (1:ℝ))) :=
    measure_mono (Set.subset_univ _)
  rw [h1, EuclideanSpace.volume_ball_fin_two, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    AddCircle.measure_univ] at h2
  simp at h2
  have : (1:ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  linarith
