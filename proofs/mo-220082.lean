import OMAStatements.S_mo_220082
import Mathlib

/-!
By orthonormality the squared norm of the finite sum is the sum of the squared
coefficients. Multiplying by R and using R ≤ w i termwise bounds it by the
weighted energy, which is at most E.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  have hn : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_trivial, sq]
  rw [hn, le_div_iff₀ hR, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) hE
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
