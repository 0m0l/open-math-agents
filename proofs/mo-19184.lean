import OMAStatements.S_mo_19184

open scoped NNReal
open OMA.S_mo_19184 ProbabilityTheory Finset

-- Variance 1/w i on the support; the cost sum is restricted to the support by sum_filter_of_ne,
-- and after splitting exp of sums into products the identity is checked one coordinate at a time.
theorem OMA.solution : type_of% @OMA.S_mo_19184.main := by
  intro n k d _ w
  refine ⟨fun i => if w i = 0 then 1 else (w i)⁻¹, fun i => by aesop (add simp pos_iff_ne_zero), ∏ i ∈ univ.filter (w · ≠ 0), (1 / k : ℝ) * ∏ j : Fin d, gaussianPDFReal 0 (w i)⁻¹ 0, prod_pos fun i hi => mul_pos (by positivity) (prod_pos fun j _ => gaussianPDFReal_pos _ _ _ (by simpa using hi)), fun x c z => ?_⟩
  rw [joint, cost, ← sum_filter_of_ne (p := (w · ≠ 0)) fun i _ => by simp +contextual]
  simp only [mul_sum, ← sum_neg_distrib, sum_div, Real.exp_sum, ← prod_mul_distrib, mul_assoc]
  refine prod_congr rfl fun i hi => congrArg _ (prod_congr rfl fun j _ => ?_)
  simp_all [gaussianPDFReal]
  left; ring_nf; simp
