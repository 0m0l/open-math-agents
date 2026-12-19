import OMAStatements.S_mo_150291
import Mathlib

/-!
The statement is false: the integrand defining `gaussHalf` is nonnegative, so `gaussHalf z ≥ 0`.
For `Λ = 1` and `u > 1` the denominator `-1/π * sqrt(2/u) * log u` is negative, so the ratio is
`≤ 0` for all large `u`, and it cannot tend to `1` (the true limit is `-1`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150291.main) := by
  intro h
  have ht := h 1 one_pos
  have h1 := ht.eventually (lt_mem_nhds (show (1:ℝ) / 2 < 1 by norm_num))
  obtain ⟨u, h1u, hu⟩ := (h1.and (Filter.eventually_gt_atTop (1:ℝ))).exists
  have key : OMA.S_mo_150291.gaussHalf ((1 - u / 1 ^ 2) / 2) /
      (-1 / Real.pi * Real.sqrt (2 / u) * Real.log (u / 1 ^ 2)) ≤ 0 := by
    apply div_nonpos_of_nonneg_of_nonpos
    · unfold OMA.S_mo_150291.gaussHalf
      apply MeasureTheory.setIntegral_nonneg measurableSet_Ioo
      intro t _
      positivity
    · have hl : 0 < Real.log (u / 1 ^ 2) := Real.log_pos (by rw [one_pow, div_one]; exact hu)
      have hs : 0 < Real.sqrt (2 / u) := Real.sqrt_pos.2 (by positivity)
      have hn : -1 / Real.pi * Real.sqrt (2 / u) < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hs
      exact (mul_neg_of_neg_of_pos hn hl).le
  exact absurd h1u (not_lt.2 (key.trans (by norm_num)))
