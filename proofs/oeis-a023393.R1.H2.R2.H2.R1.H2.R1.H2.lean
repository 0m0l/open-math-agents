import OMAReductions.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro x hx _
  have h : 1 ≤ 1 + 12*x := by linarith
  have hp : 0 < (1 + 12*x)^5 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp, one_mul]
    exact le_self_pow₀ h (by decide)
  · intro hx'
    have h' : (13:ℝ)^5 ≤ (1+12*x)^5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num) h'
