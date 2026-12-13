import FormalConjectures.OEIS.«189286»

-- SPDX-License-Identifier: Apache-2.0
-- Original Lean proof by @Genbox.

/-! Vandermonde's identity controls the binomial factors in the convolution.
The bounds differ from `64 ^ n` by polynomial factors, which disappear after taking nth roots. -/

open Filter Topology OeisA189286

/-- The integer term `C(6k,3k) C(3k,k)`. -/
def T (k : ℕ) : ℕ := (6 * k).choose (3 * k) * (3 * k).choose k

/-- The convolution sum. -/
def S (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), T k * T (n - k)

lemma ae (n : ℕ) :
    (a n : ℝ) = (S n : ℝ) / ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
  have : a n = (S n : ℚ) / ((2 * (n : ℚ) - 1) * ((3 * n).choose n : ℚ)) := by
    simp [a, tTerm, S, T]
  rw [this]
  push_cast
  rfl

lemma vd (n k : ℕ) (hk : k ≤ n) :
    (3 * k).choose k * (3 * (n - k)).choose (n - k) ≤ (3 * n).choose n := by
  rw [show 3 * n = 3 * k + 3 * (n - k) by omega, Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ =>
    (3 * k).choose ij.1 * (3 * (n - k)).choose ij.2) (fun _ _ => Nat.zero_le _)
    (a := (k, n - k)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hk))

lemma su (n : ℕ) : S n ≤ (n + 1) * (64 ^ n * (3 * n).choose n) := by
  calc
    S n ≤ ∑ k ∈ Finset.range (n + 1), 64 ^ n * (3 * n).choose n := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (2 : ℕ) ^ (6 * k) * 2 ^ (6 * (n - k)) = 64 ^ n := by
        rw [← pow_add, show 6 * k + 6 * (n - k) = 6 * n by omega, pow_mul]
        norm_num
      simp only [T]
      rw [mul_mul_mul_comm, ← hpow]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))
        (vd n k hkn)
    _ = _ := by simp [Nat.mul_comm]

lemma sl (n : ℕ) : T n ≤ S n := by
  simpa [S, T] using Finset.single_le_sum
    (f := fun k => T k * T (n - k)) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

lemma ce (n : ℕ) : 64 ^ n ≤ (6 * n + 1) * (6 * n).choose (3 * n) := by
  rw [show (64 : ℕ) = 4 ^ 3 by rfl, ← pow_mul, show 6 * n = 2 * (3 * n) by omega]
  exact Nat.four_pow_le_two_mul_add_one_mul_central_binom (3 * n)

lemma hh (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < (3 * n).choose n ∧ (1 : ℝ) ≤ n ∧
    (0 : ℝ) < (2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ) := by
  have hc : (0 : ℝ) < (3 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have hz : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hc, hz, mul_pos (by linarith) hc⟩

lemma au (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) ≤ 2 * 64 ^ n := by
  rw [ae]
  obtain ⟨hc, hz, hd⟩ := hh n hn
  rw [div_le_iff₀ hd]
  have hS : (S n : ℝ) ≤ (n + 1) * (64 ^ n * (3 * n).choose n) := by exact_mod_cast su n
  have h64 : (0 : ℝ) ≤ 64 ^ n * (3 * n).choose n := by positivity
  nlinarith

lemma al (n : ℕ) (hn : 1 ≤ n) :
    (64 : ℝ) ^ n / (14 * (n : ℝ) ^ 2) ≤ a n := by
  rw [ae]
  obtain ⟨hc, hz, hd⟩ := hh n hn
  rw [le_div_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hS : ((6 * n).choose (3 * n) : ℝ) * (3 * n).choose n ≤ S n := by
    exact_mod_cast sl n
  have hC : (64 : ℝ) ^ n ≤ (6 * n + 1) * (6 * n).choose (3 * n) := by
    exact_mod_cast ce n
  have hB : (0 : ℝ) ≤ (6 * n).choose (3 * n) := by positivity
  have k1 : (64 : ℝ) ^ n * ((2 * n - 1) * (3 * n).choose n) ≤
      (6 * n + 1) * (6 * n).choose (3 * n) * ((2 * n - 1) * (3 * n).choose n) :=
    mul_le_mul_of_nonneg_right hC hd.le
  have k2 : (6 * (n : ℝ) + 1) * (2 * n - 1) ≤ 14 * n ^ 2 := by nlinarith
  have k3 : (6 * (n : ℝ) + 1) * (6 * n).choose (3 * n) * ((2 * n - 1) * (3 * n).choose n) ≤
      14 * n ^ 2 * ((6 * n).choose (3 * n) * (3 * n).choose n) := by
    have := mul_le_mul_of_nonneg_right k2 (mul_nonneg hB hc.le)
    nlinarith
  have k4 : 14 * (n : ℝ) ^ 2 * ((6 * n).choose (3 * n) * (3 * n).choose n) ≤
      14 * n ^ 2 * S n :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  nlinarith

lemma rt (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow hc.ne').tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat

lemma nt : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
  tendsto_rpow_div.comp tendsto_natCast_atTop_atTop

theorem OMA.solution : type_of% @OeisA189286.conjecture_2 := by
  have hq : ∀ n : ℕ, 1 ≤ n → ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := by
    intro n hn
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by omega)
  have hL : Tendsto (fun n : ℕ => 64 / ((14 : ℝ) ^ (1 / (n : ℝ)) *
      ((n : ℝ) ^ (1 / (n : ℝ))) ^ 2)) atTop (𝓝 64) := by
    have h2 := (tendsto_const_nhds (x := (64 : ℝ))).div ((rt 14 (by norm_num)).mul (nt.pow 2)) (by norm_num)
    rwa [show (64 : ℝ) / (1 * 1 ^ 2) = 64 by norm_num] at h2
  have hU : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ)) * 64) atTop (𝓝 64) := by
    simpa using (rt 2 (by norm_num)).mul_const (64 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hz : (0 : ℝ) < n := by exact_mod_cast hn
    have lo := al n hn
    have ps : (0 : ℝ) ≤ (64 : ℝ) ^ n / (14 * (n : ℝ) ^ 2) := by positivity
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow ps lo (by positivity))
    rw [Real.div_rpow (by positivity) (by positivity), hq n hn,
      Real.mul_rpow (by norm_num) (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hz.le,
      ← Real.rpow_mul hz.le, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have lo := al n hn
    have ps : (0 : ℝ) ≤ (64 : ℝ) ^ n / (14 * (n : ℝ) ^ 2) := by positivity
    refine (Real.rpow_le_rpow (ps.trans lo) (au n hn) (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), hq n hn]
