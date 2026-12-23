import OMAStatements.S_mo_362278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362278.main := by
  intro n R v h hh B hB hR
  set S := ∑ j, ‖v j‖ ^ 2 with hS
  have hsum : (∑ j, ‖v j‖) ^ 2 ≤ n * S := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖v j‖)
    simpa using this
  have key : ∀ i, -((n:ℝ) * B * S) ≤ ∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
    intro i
    have h1 : ∀ j k, -(B * (‖v j‖ * ‖v k‖)) ≤ (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
      intro j k
      have := Complex.abs_re_le_norm (R i j k * v j * (starRingEnd ℂ) (v k))
      rw [norm_mul, norm_mul, Complex.norm_conj] at this
      have h2 : ‖R i j k‖ * ‖v j‖ * ‖v k‖ ≤ B * (‖v j‖ * ‖v k‖) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hR i j k) (by positivity)
      linarith [neg_abs_le (R i j k * v j * (starRingEnd ℂ) (v k)).re]
    have e : ∑ j, ∑ k, -(B * (‖v j‖ * ‖v k‖)) = -(B * (∑ j, ‖v j‖) ^ 2) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    calc -((n:ℝ) * B * S) ≤ -(B * (∑ j, ‖v j‖) ^ 2) := by nlinarith
      _ = ∑ j, ∑ k, -(B * (‖v j‖ * ‖v k‖)) := e.symm
      _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith [key i]) (hh i).le
