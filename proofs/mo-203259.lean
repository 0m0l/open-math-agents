import OMAStatements.S_mo_203259

open Finset

-- T is the topology marginal; L is K divided by it, falling back to a point mass on the old labels when the marginal vanishes.
-- Both directions then close by one simp_all call.
theorem OMA.solution : type_of% @OMA.S_mo_203259.main := by
  classical
  refine fun N A _ _ K => ⟨fun h => ⟨fun s g => ∑ a, K s (g,a), fun s g a => ite (∑ b, K s (g,b) = 0) (ite (a = s.2) 1 0) (K s (g,a) / ∑ b, K s (g,b)), ?_⟩, fun ⟨T,L,h⟩ s => ?_⟩ <;> simp_all [S_mo_203259.ProbRow, mul_nonneg, div_nonneg, sum_nonneg, ← sum_div, ← mul_sum, sum_eq_zero_iff_of_nonneg, mul_div_cancel₀, apply_ite, Fintype.sum_prod_type]
