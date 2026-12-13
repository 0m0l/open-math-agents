import OMAStatements.S_mo_76592
import Mathlib

/-!
Write the number of terms as the sum of the exponentials minus the sum of the differences
exp(iθ) - 1. Each difference has norm at most |θ|, so the triangle inequality gives
card ≤ ‖Σ exp(iθ)‖ + Σ |θ|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h4 : ((S.card : ℕ) : ℂ) = ∑ i ∈ S, Complex.exp (Complex.I * θ i)
      - ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have h2 : ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤ ∑ i ∈ S, |θ i| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)).trans_eq (Real.norm_eq_abs _))
  have h5 := norm_sub_le (∑ i ∈ S, Complex.exp (Complex.I * θ i))
    (∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1))
  rw [← h4, Complex.norm_natCast] at h5
  linarith
