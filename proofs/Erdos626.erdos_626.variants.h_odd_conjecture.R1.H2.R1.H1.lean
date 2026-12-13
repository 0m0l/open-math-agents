import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

open Filter Topology

theorem OMA.solution :
    OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 := by
  intro hcore m hodd hm5 ε hε
  set r : ℕ := max (m + 1) ⌈1 / ε⌉₊
  have hrm : m + 1 ≤ r := le_max_left _ _
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm1_posR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1r_le : (1 : ℝ) / (r : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (r : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right (m + 1) ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hr_posR]
    have h1 := (div_lt_iff₀ hε).mp (lt_of_le_of_lt hceil (lt_add_one _))
    have h2 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨N, hN⟩ := hcore m hodd hm5 r hrm
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hbound : (n : ℝ) ^ ((2 * r - (m + 1) : ℕ) : ℝ) ≤
      (Erdos626.h m n : ℝ) ^ ((r * (m + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN n hnN
  have hrm_posR : (0 : ℝ) < ((r * (m + 1) : ℕ) : ℝ) := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hbound
    (by positivity : (0 : ℝ) ≤ 1 / ((r * (m + 1) : ℕ) : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hrm_posR.ne', Real.rpow_one] at hpow
  have hexp : 2 / ((m : ℝ) + 1) - ε ≤ ((2 * r - (m + 1) : ℕ) : ℝ) * (1 / ((r * (m + 1) : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : m + 1 ≤ 2 * r)]
    push_cast
    have hsimp : (2 * (r : ℝ) - ((m : ℝ) + 1)) * (1 / ((r : ℝ) * ((m : ℝ) + 1))) =
        2 / ((m : ℝ) + 1) - 1 / (r : ℝ) := by
      field_simp [hr_posR.ne', hm1_posR.ne']
    linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1R hexp) hpow
