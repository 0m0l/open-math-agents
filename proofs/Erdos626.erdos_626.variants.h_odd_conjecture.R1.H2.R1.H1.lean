import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

-- Step Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1
-- Credit: @PythonProgrammer77
open Filter

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 := by
  intro bounds m hm hm5 ε hε
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / ε)
  let r := max s (m+1)
  have hr : m+1 ≤ r := le_max_right _ _
  have hrε : 1 ≤ (r : ℝ) * ε := by
    apply le_of_lt
    apply (div_lt_iff₀ hε).mp
    exact lt_of_lt_of_le hs (by exact_mod_cast (le_max_left s (m+1)))
  obtain ⟨N,hN⟩ := bounds m hm hm5 r hr
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have base : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have sub : m+1≤2*r := by omega
  have factor : 0 < (↑(r*(m+1)) : ℝ) := by exact_mod_cast (show 0 < r*(m+1) by positivity)
  have exponent :
      (2 / ((m : ℝ)+1)-ε) * ↑(r*(m+1)) ≤ (↑(2*r-(m+1)) : ℝ) := by
    rw [Nat.cast_sub sub]
    push_cast
    have pos : (0 : ℝ) < m+1 := by positivity
    have eq : 2 / ((m : ℝ)+1) * ((r : ℝ)*(m+1)) = 2*r := by
      field_simp
    nlinarith only [eq,mul_le_mul_of_nonneg_right hrε pos.le]
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _) factor).mp
  rw [←Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_natCast]
  calc
    _ ≤ (n : ℝ) ^ (↑(2*r-(m+1)) : ℝ) := Real.rpow_le_rpow_of_exponent_le base exponent
    _ = (n : ℝ) ^ (2*r-(m+1)) := Real.rpow_natCast _ _
    _ ≤ _ := by exact_mod_cast hN n ((le_max_left N 1).trans hn)
