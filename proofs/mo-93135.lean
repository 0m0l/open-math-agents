import OMAStatements.S_mo_93135
import Mathlib.Algebra.BigOperators.Field

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro V _ _ _ Γ A _ _ d _ hreg _
  have hA : (∑ v : V, (A.degree v : ℝ)) = 2 * (A.edgeFinset.card : ℝ) := by
    exact_mod_cast A.sum_degrees_eq_twice_card_edges
  have hΓ : d * Fintype.card V = 2 * Γ.edgeFinset.card := by
    simpa [hreg, Nat.mul_comm] using Γ.sum_degrees_eq_twice_card_edges
  have hΓ' : (d : ℝ) * (Fintype.card V : ℝ) = 2 * (Γ.edgeFinset.card : ℝ) := by
    exact_mod_cast hΓ
  simp only [hreg]
  rw [← Finset.sum_div, hA, inv_mul_eq_div, div_div, hΓ']
  exact mul_div_mul_left _ _ two_ne_zero
