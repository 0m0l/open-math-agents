import OMAStatements.S_mo_479063
import Mathlib

/-!
Write g k n = (1/(k+1))^(2(n+1)) / (2(n+1))!. For fixed n, the sum over k is
zeta(2(n+1)) / (2(n+1))!; for fixed k, the sum over n is cosh(1/(k+1)) - 1 (the cosh series
without its constant term). The double series of nonnegative terms is summable (bounded by
(1/(k+1))^2 / (2(n+1))!), so the two iterated sums agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_479063.main := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, ∀ k n,
      g k n = (1 / ((k : ℝ) + 1)) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) :=
    ⟨_, fun _ _ => rfl⟩
  have hcosh : ∀ k : ℕ, HasSum (fun n => g k n) (Real.cosh (1 / ((k : ℝ) + 1)) - 1) := by
    intro k
    have h := Real.hasSum_cosh (1 / ((k : ℝ) + 1))
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    simp only [hg]
    exact h
  have hzeta : ∀ n : ℕ, riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ) =
      ((∑' k : ℕ, g k n : ℝ) : ℂ) := by
    intro n
    have h1 : 1 < (((2 * (n + 1) : ℕ) : ℂ)).re := by
      rw [Complex.natCast_re]
      norm_cast
      omega
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, Complex.ofReal_tsum, ← tsum_div_const]
    congr 1
    funext k
    rw [Complex.cpow_natCast, hg]
    simp
  have hA : Summable fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2 := by
    have := (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
    refine this.congr fun k => ?_
    rw [Nat.cast_add, Nat.cast_one, one_div_pow]
  have hB : Summable fun n : ℕ => (1 : ℝ) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) :=
    (summable_nat_add_iff 1).2 (Real.hasSum_cosh 1).summable
  have hsum : Summable (Function.uncurry g) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      (Summable.mul_of_nonneg hA hB (Pi.le_def.2 fun k => by simp only [Pi.zero_apply]; positivity)
        (Pi.le_def.2 fun n => by simp only [Pi.zero_apply]; positivity))
    · obtain ⟨k, n⟩ := p
      show 0 ≤ g k n
      rw [hg]
      positivity
    · obtain ⟨k, n⟩ := p
      show g k n ≤ (1 / ((k : ℝ) + 1)) ^ 2 *
        ((1 : ℝ) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
      rw [hg, one_pow, mul_one_div]
      have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        simp
      exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity)
  rw [tsum_congr hzeta, ← Complex.ofReal_tsum, hsum.tsum_comm]
  congr 1
  exact tsum_congr fun k => (hcosh k).tsum_eq
