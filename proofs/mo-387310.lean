import OMAStatements.S_mo_387310
import Mathlib

open MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_387310.main := by
  intro d s c hs hc u x
  intro g μ K hA hB
  have hK : ∀ y, K y = c / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := fun y => rfl
  have e1 : OMA.S_mo_387310.fractionalLaplacian s c (fun y => ∑ i, (g y i) ^ 2) x
      = ∑ i, (2 * g x i * ∫ y, (g x i - g y i) * K y ∂μ - ∫ y, (g x i - g y i) ^ 2 * K y ∂μ) := by
    have hfun : (fun y => ((∑ i, (g x i) ^ 2) - ∑ i, (g y i) ^ 2) *
          (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
        = fun y => ∑ i, (2 * g x i * ((g x i - g y i) * K y) - (g x i - g y i) ^ 2 * K y) := by
      funext y
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hK y]
      ring
    show ∫ y, ((∑ i, (g x i) ^ 2) - ∑ i, (g y i) ^ 2) *
          (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ∂μ = _
    rw [hfun, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub, integral_const_mul]
      · exact (hA i).const_mul _
      · exact hB i
    · intro i _
      exact ((hA i).const_mul _).sub (hB i)
  have e2 : ∀ i, OMA.S_mo_387310.fractionalLaplacian s c (fun y => g y i) x
      = ∫ y, (g x i - g y i) * K y ∂μ := fun i => rfl
  have e3 : (∫ y, (∑ i, (g x i - g y i) ^ 2) * K y ∂μ)
      = ∑ i, ∫ y, (g x i - g y i) ^ 2 * K y ∂μ := by
    rw [← integral_finset_sum _ (fun i _ => hB i)]
    congr 1
    funext y
    rw [Finset.sum_mul]
  rw [e1, e3]
  simp only [e2]
  simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring
