import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H3 := by
  unfold OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H3
  intro C ε hC hε
  have ht : Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ)) ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 2 (by norm_num)
    have h2 : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    refine (h1.comp h2).congr fun k => ?_
    simp only [Function.comp]
    congr 1
    ring
  have ht2 := ht.const_mul (8 * C * Real.log 2 ^ 2)
  rw [mul_zero] at ht2
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht2.eventually (gt_mem_nhds hε))
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  refine (le_of_eq ?_).trans (hK _ (le_max_left K 1)).le
  ring
