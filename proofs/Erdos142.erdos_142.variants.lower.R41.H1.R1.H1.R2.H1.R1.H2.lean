import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H1_R1.H2 := by
  intro D J h01 hstep
  refine ⟨((J : ℝ) + 1) ^ 4, by positivity, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x hx
    obtain ⟨hx0, hx1⟩ := h01 j x hx
    by_cases hj : J ≤ j
    · obtain ⟨k, hkj, hk2, y, hy, hxy⟩ := hstep j hj x hx
      have hc : (j : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hk2
      have hp : ((j : ℝ) + 1) ^ 4 ≤ (2 * ((k : ℝ) + 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hc 4
      have hk4 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := by positivity
      calc x * ((j : ℝ) + 1) ^ 4 ≤ x * (2 * ((k : ℝ) + 1)) ^ 4 :=
            mul_le_mul_of_nonneg_left hp hx0
        _ = (16 * x) * ((k : ℝ) + 1) ^ 4 := by ring
        _ ≤ y * ((k : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_right hxy hk4
        _ ≤ ((J : ℝ) + 1) ^ 4 := ih k hkj y hy
    · have hjJ : j ≤ J := by omega
      have hjJ' : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
      have hc : (j : ℝ) + 1 ≤ (J : ℝ) + 1 := by linarith
      have hp : ((j : ℝ) + 1) ^ 4 ≤ ((J : ℝ) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hc 4
      have hj4 : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ 4 := by positivity
      have h1 : x * ((j : ℝ) + 1) ^ 4 ≤ 1 * ((j : ℝ) + 1) ^ 4 :=
        mul_le_mul_of_nonneg_right hx1 hj4
      linarith
