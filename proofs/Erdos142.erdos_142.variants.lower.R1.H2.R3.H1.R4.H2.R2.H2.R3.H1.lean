import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R3
open Real
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R3.H1 := by
  intro A B x N hA hB hx hexp
  have hxB : (1 : ℝ) ≤ x ^ B := one_le_rpow hx (by linarith)
  have h3le : (3 : ℝ) ≤ max A 3 * x ^ B := by
    have hm : (3 : ℝ) ≤ max A 3 := le_max_right A 3
    nlinarith
  have he1 : (2.718 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have he3 : (16 : ℝ) ≤ exp 3 := by
    have h1 : exp 3 = (exp 1) ^ 3 := by
      rw [← exp_nat_mul]; norm_num
    rw [h1]
    nlinarith [sq_nonneg (exp 1)]
  have h16R : (16 : ℝ) ≤ (N : ℝ) := le_trans (he3.trans (exp_le_exp.mpr h3le)) hexp
  exact_mod_cast h16R
