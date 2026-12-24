import OMAReductions.R_oeis_a089763_R1_H2_R1

namespace OMA.F1A089763

open scoped ArithmeticFunction.vonMangoldt

/-- The non-prime terms of `Λ` below `10^n` are `ψ - θ` at `10^n` (up to the term at `10^n`
itself, which is nonnegative); Mathlib's `Chebyshev.psi_sub_theta_le` bounds this by
`2 √x log x = 2 n log 10 √x`, and `log 10 < log 16 < 4`. -/
theorem H2_holds : OMA.R_oeis_a089763_R1_H2_R1.H2 := by
  show ∀ n : ℕ, 0 < n →
    (∑ p ∈ (Finset.range (10 ^ n)).filter (fun p => ¬p.Prime), Λ p) <
      8 * (n : ℝ) ^ 2 * Real.sqrt ((10 : ℝ) ^ n)
  intro n hn
  have hXr : (((10 ^ n : ℕ)) : ℝ) = (10 : ℝ) ^ n := by push_cast; ring
  have hx1 : (1 : ℝ) ≤ (((10 ^ n : ℕ)) : ℝ) := by
    have : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have h1 : (∑ p ∈ (Finset.range (10 ^ n)).filter (fun p => ¬p.Prime), Λ p)
      ≤ ∑ p ∈ (Finset.Ioc 0 (10 ^ n)).filter (fun p => ¬p.Prime), Λ p := by
    have hsub : (Finset.range (10 ^ n)).filter (fun p => ¬p.Prime) ⊆
        insert 0 ((Finset.Ioc 0 (10 ^ n)).filter (fun p => ¬p.Prime)) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
        right
        exact ⟨⟨h, hm.1.le⟩, hm.2⟩
    calc _ ≤ ∑ p ∈ insert 0 ((Finset.Ioc 0 (10 ^ n)).filter (fun p => ¬p.Prime)), Λ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := by
          rw [Finset.sum_insert (by simp)]
          simp
  have h2 : ∑ p ∈ (Finset.Ioc 0 (10 ^ n)).filter (fun p => ¬p.Prime), Λ p
      = Chebyshev.psi (((10 ^ n : ℕ)) : ℝ) - Chebyshev.theta (((10 ^ n : ℕ)) : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have h3 := Chebyshev.psi_sub_theta_le hx1
  rw [hXr] at h2 h3
  have hlog : Real.log ((10 : ℝ) ^ n) = n * Real.log 10 := by
    rw [Real.log_pow]
  have hl10 : Real.log 10 < 4 := by
    have h16 : Real.log 10 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
    have h16' : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have hsq : 0 < Real.sqrt ((10 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkey : 0 < Real.sqrt ((10 : ℝ) ^ n) * n * (4 * n - Real.log 10) :=
    mul_pos (mul_pos hsq (by linarith)) (by linarith)
  rw [hlog] at h3
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ 2 * Real.sqrt ((10 : ℝ) ^ n) * (n * Real.log 10) := h3
    _ < 8 * (n : ℝ) ^ 2 * Real.sqrt ((10 : ℝ) ^ n) := by nlinarith [hkey]

end OMA.F1A089763

theorem OMA.solution : OMA.R_oeis_a089763_R1_H2_R1.H2 := OMA.F1A089763.H2_holds
