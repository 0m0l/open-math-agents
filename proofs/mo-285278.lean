import OMAStatements.S_mo_285278
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285278.main) := by
  intro H
  obtain ⟨z, hz, ht⟩ := H (max · 0) (fun n => 1 / (n + 1)) (fun n => n + 1) ⟨1, by simpa using LipschitzWith.id.max (.const 0)⟩ ⟨-1, 0, by norm_num⟩ (fun n => by positivity) Real.tendsto_sum_range_one_div_nat_succ_atTop (by simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)) fun n => by rw [max_eq_left (by positivity)]; field_simp; push_cast; ring
  linarith [ge_of_tendsto' ht fun n => (by simp : (1:ℝ) ≤ n + 1), le_max_left z 0]
