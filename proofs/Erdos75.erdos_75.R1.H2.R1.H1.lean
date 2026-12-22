import OMAReductions.R_Erdos75_erdos_75_R1_H2_R1

open Cardinal Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1_H2_R1.H1 := by
  rintro ⟨V, G, hχ, hV, hG⟩
  refine ⟨V, G, hχ, hV, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := hG (max k 2) (le_max_right _ _)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn S hS => ?_⟩
  obtain ⟨I, hIS, hI, hlt⟩ := hN n (le_of_max_le_left hn) S hS
  refine ⟨I, hIS, hI, ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [max_eq_right (by norm_num)] at hlt
    simp only [Nat.reduceSub, pow_one] at hlt
    have hI2 : 2 ≤ I.card := by
      by_contra hc
      push Not at hc
      have : I.card ^ 2 ≤ 1 := by
        interval_cases h : I.card <;> simp
      omega
    norm_num
    exact_mod_cast (show 1 < I.card by omega)
  · rw [max_eq_left hk2] at hlt
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h1 : ((n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) ^ k < (I.card : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (1 - (1 : ℝ) / k) * k = ((k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega)]; field_simp; ring,
        Real.rpow_natCast]
      exact_mod_cast hlt
    exact lt_of_pow_lt_pow_left₀ k (Nat.cast_nonneg _) h1
