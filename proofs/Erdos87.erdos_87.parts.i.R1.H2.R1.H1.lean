import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

open SimpleGraph Filter Finset

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := h (m0 + 2) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk V _ G hχ hcl hcard => ?_⟩
  set m : ℕ := m0 + 2 with hm
  have hmR : (m : ℝ) = (m0 : ℝ) + 2 := by rw [hm]; push_cast; ring
  have hm1R : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hmpos : (0 : ℝ) < m := by rw [hmR]; positivity
  set q : ℝ := ((m : ℝ) - 1) / m with hq
  have hqε : 1 - ε ≤ q := by
    rw [hq, sub_div, div_self hmpos.ne', hmR]
    have : 1 / ((m0 : ℝ) + 2) ≤ 1 / ((m0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hpow : (1 - ε) ^ k ≤ q ^ k := pow_le_pow_left₀ (by linarith) hqε k
  have hmq : (m : ℝ) ^ k * q ^ k = ((m : ℝ) - 1) ^ k := by
    rw [← mul_pow, hq, mul_div_cancel₀ _ hmpos.ne']
  have hRnn : (0 : ℝ) ≤ (diagonalRamsey k : ℝ) := Nat.cast_nonneg _
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hmpos k
  have hc1 : (Fintype.card V : ℝ) ≤ q ^ k * (diagonalRamsey k : ℝ) :=
    le_trans hcard (mul_le_mul_of_nonneg_right hpow hRnn)
  have hc2 : m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k := by
    have : (m : ℝ) ^ k * (Fintype.card V : ℝ) ≤ ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) := by
      rw [← hmq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hc1 hmk.le
    rw [← hm1R] at this
    exact_mod_cast this
  have hc3 := hK k hk V G hχ hcl hc2
  have hc4 : ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) <
      (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := by
    rw [← hm1R]; exact_mod_cast hc3
  rw [← hmq, mul_assoc] at hc4
  have hc5 : q ^ k * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ) :=
    lt_of_mul_lt_mul_left hc4 hmk.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hRnn) hc5
