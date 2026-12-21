import OMAStatements.S_arxiv_2012_15653

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [sum_bernoulli, if_neg (by omega)]
  · intro n hn
    have hspec := bernoulli_spec' n
    rw [if_neg (by omega)] at hspec
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((a + b).choose b : ℚ) / ((b : ℚ) + 1) * bernoulli a)] at hspec
    rw [← hspec]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel' hk_le, Nat.choose_symm hk_le]
    have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk_le
    rw [hcast]
    ring
  · intro n hn
    have hfac : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
    rw [← mul_right_inj' hfac]
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ range (n + 1),
        ((n + 2).factorial : ℚ) *
          (bernoulli (n - k) / (((n - k).factorial : ℚ) * ((k + 2).factorial : ℚ))) =
        ((n + 2).choose (n - k) : ℚ) * bernoulli (n - k) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : (n + 2).choose (n - k) * ((n - k).factorial * (k + 2).factorial) =
          (n + 2).factorial := by
        have hsub : n + 2 - (n - k) = k + 2 := by omega
        rw [← hsub, ← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : n - k ≤ n + 2)
      have hchq : ((n + 2).choose (n - k) : ℚ) *
          (((n - k).factorial : ℚ) * ((k + 2).factorial : ℚ)) = ((n + 2).factorial : ℚ) := by
        exact_mod_cast hch
      have hden : ((n - k).factorial : ℚ) * ((k + 2).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hden]
      rw [← hchq]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hrefl := Finset.sum_range_reflect (fun j => ((n + 2).choose j : ℚ) * bernoulli j) (n + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl]
    have hsum := sum_bernoulli (n + 2)
    rw [if_neg (by omega), Finset.sum_range_succ] at hsum
    have hch1 : (n + 2).choose (n + 1) = n + 2 := Nat.choose_succ_self_right (n + 1)
    have hfac1 : ((n + 2).factorial : ℚ) = (n + 2 : ℚ) * ((n + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac1_ne : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [hch1] at hsum
    push_cast at hsum
    have hsum' : ∑ j ∈ range (n + 1), ((n + 2).choose j : ℚ) * bernoulli j =
        -((n : ℚ) + 2) * bernoulli (n + 1) := by linarith
    rw [hsum', hfac1]
    field_simp [hfac1_ne]
  · intro n hodd hne1
    have hgt : 1 < n := by
      rcases eq_or_ne n 0 with rfl | hne0
      · exact absurd hodd (by decide)
      · omega
    exact bernoulli_eq_zero_of_odd hodd hgt
  · intro n hn
    have hzeta := riemannZeta_two_mul_nat (by omega : n ≠ 0)
    rw [hzeta]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : (((2 * n).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow2 : (2 * (Real.pi : ℂ)) ^ (2 * n) =
        2 * (2 : ℂ) ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) := by
      rw [mul_pow]
      congr 1
      have h2n : 1 ≤ 2 * n := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h2n]
      rw [pow_succ']
    have hneg : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hpow2]
    field_simp [hpi, hfac]
    rw [hneg, mul_one]
