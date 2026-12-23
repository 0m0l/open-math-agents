import OMAReductions.R_arxiv_2107_06974_R1

open OMA.S_arxiv_2107_06974 Finset Equiv

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1.H2 := by
  intro r n k hr count
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero]
    positivity
  let d := 2*r-1
  have hd : d ≠ 0 := by unfold d; omega
  have hs : k.factorial ^ d ≤ (n ^ r)^k := by
    calc
      _ = k.factorial ^ r * k.factorial ^ (r-1) := by
        rw [← pow_add, show d = r+(r-1) by unfold d; omega]
      _ ≤ k.factorial ^ r * n.choose k ^ r := Nat.mul_le_mul_left _ count
      _ = (n.descFactorial k)^r := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_pow]
      _ ≤ (n^k)^r := Nat.pow_le_pow_left (Nat.descFactorial_le_pow n k) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k r]
  have low : (k : ℝ)^k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) := by
    have e := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    rw [← Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp e
  have rt : ((n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) ^ d = (n : ℝ)^r := by
    have eq : (d : ℝ) = 2 * (r : ℝ) - 1 := by
      unfold d
      rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]
      push_cast
      rfl
    rw [← Real.rpow_mul_natCast (by positivity), ← eq,
        div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ hk (by positivity)
  apply le_of_pow_le_pow_left₀ hd (by positivity)
  refine (pow_le_pow_left₀ (by positivity) low d).trans ?_
  rw [mul_pow, mul_pow _ _ k, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pow_mul, Nat.mul_comm k d, pow_mul, rt]
  exact_mod_cast hs
