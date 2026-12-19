import OMAStatements.S_mo_250738
import Mathlib
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_250738.main := by
  refine ⟨fun u => ?_, fun u => ?_, fun Ω _ μ f hf => ?_⟩
  · rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    ring_nf
  · have := min_le_left (1:ℝ) (u ^ 2)
    linarith
  · have hA : MeasurableSet {x | |f x| ≤ 1} := measurableSet_le hf.abs measurable_const
    rw [← lintegral_add_compl _ hA]
    congr 1
    · apply setLIntegral_congr_fun hA
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      have : f x ^ 2 ≤ 1 := by
        have := sq_abs (f x)
        nlinarith [abs_nonneg (f x)]
      simp only [min_eq_right this]
    · have hc : {x | |f x| ≤ 1}ᶜ = {x | 1 < |f x|} := by
        ext x
        simp
      rw [hc]
      have hB : MeasurableSet {x | 1 < |f x|} := measurableSet_lt measurable_const hf.abs
      rw [setLIntegral_congr_fun hB (g := fun _ => 1)]
      · simp
      · intro x hx
        simp only [Set.mem_setOf_eq] at hx
        have : 1 ≤ f x ^ 2 := by
          have := sq_abs (f x)
          nlinarith
        simp [min_eq_left this]
