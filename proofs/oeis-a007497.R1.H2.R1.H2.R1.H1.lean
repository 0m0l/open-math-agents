import OMAReductions.R_oeis_a007497_R1_H2_R1_H2_R1

-- Step oeis-a007497.R1.H2.R1.H2.R1.H1: the growth bound log a(n) <= 2 n log n for n > 55,
-- where a is A007497 (a 1 = 2, a (n+1) = sigma (a n)).
-- Idea: sigma(m) = sum of m/d over d | m <= m * H_m <= m * (1 + log m), so
-- log a(n+1) <= log a(n) + log (1 + log a(n)); induct from n = 2 (a 2 = 3) using log n <= n / 2.

open OMA.S_oeis_a007497

namespace OMA.A007497Growth

/-- The elementary bound sigma(m) <= m * (1 + log m). -/
lemma sigma_le_mul_one_add_log (m : ℕ) :
    (ArithmeticFunction.sigma 1 m : ℝ) ≤ (m : ℝ) * (1 + Real.log m) := by
  have h1 : (ArithmeticFunction.sigma 1 m : ℝ) = ∑ d ∈ m.divisors, (m : ℝ) / (d : ℝ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors m (fun d => d)]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hd0 : ((d : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  have h2 : ∑ d ∈ m.divisors, (m : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 m, (m : ℝ) / (d : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    · intro d _ _
      positivity
  have h3 : ∑ d ∈ Finset.Icc 1 m, (m : ℝ) / (d : ℝ) = (m : ℝ) * ((harmonic m : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [div_eq_mul_inv]
  have h4 : ((harmonic m : ℚ) : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log m
  rw [h1]
  refine le_trans h2 ?_
  rw [h3]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m)

/-- log n <= n / 2 for positive n. -/
lemma log_le_half (n : ℕ) (hn : 0 < n) : Real.log n ≤ (n : ℝ) / 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div hnpos.ne' (by norm_num)] at h
  have h2 := Real.log_two_lt_d9
  linarith

lemma a_pos : ∀ n : ℕ, 0 < a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_pos (n + 1)
    change 0 < ArithmeticFunction.sigma 1 (a (n + 1))
    exact ArithmeticFunction.sigma_pos 1 _ (by omega)

lemma a_two : a 2 = 3 := by
  decide

/-- The growth bound, for every n >= 2. -/
lemma growth : ∀ n : ℕ, 2 ≤ n → Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [a_two]
    have h : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h ⊢
    linarith
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hrec : a (k + 1 + 1) = ArithmeticFunction.sigma 1 (a (k + 1)) := rfl
    have hm : 0 < a (k + 1) := a_pos (k + 1)
    have hmR : (0 : ℝ) < (a (k + 1) : ℝ) := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ (a (k + 1) : ℝ) := by exact_mod_cast hm
    have hL0 : 0 ≤ Real.log (a (k + 1) : ℝ) := Real.log_nonneg hm1
    have hsig := sigma_le_mul_one_add_log (a (k + 1))
    have hsigpos : (0 : ℝ) < (ArithmeticFunction.sigma 1 (a (k + 1)) : ℝ) := by
      exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (by omega)
    -- log sigma(m) <= log m + log (1 + log m)
    have hstep : Real.log (ArithmeticFunction.sigma 1 (a (k + 1)) : ℝ) ≤
        Real.log (a (k + 1) : ℝ) + Real.log (1 + Real.log (a (k + 1) : ℝ)) := by
      have h := Real.log_le_log hsigpos hsig
      rwa [Real.log_mul hmR.ne' (by linarith)] at h
    -- 1 + log m <= (n + 1)^2
    set n : ℕ := k + 1 with hn_def
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      rw [hn_def]
      positivity
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := log_le_half n (by omega)
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hbound : 1 + Real.log (a n : ℝ) ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
      have h1 : 2 * (n : ℝ) * Real.log n ≤ 2 * (n : ℝ) * ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hlogn (by positivity)
      nlinarith
    have hlog2 : Real.log (1 + Real.log (a n : ℝ)) ≤ 2 * Real.log ((n : ℝ) + 1) := by
      have h := Real.log_le_log (by linarith) hbound
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hmono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hnpos (by linarith)
    have hmul : 2 * (n : ℝ) * Real.log n ≤ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    rw [hrec]
    push_cast
    linarith

end OMA.A007497Growth

theorem OMA.solution : OMA.R_oeis_a007497_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact OMA.A007497Growth.growth n (by omega)
