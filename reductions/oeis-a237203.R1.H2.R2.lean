import OMAReductions.R_oeis_a237203_R1

-- Problem: oeis-a237203.R1.H2 (Reduction R2)
-- Eliminates the `2 * k < n` admissibility constraint unconditionally for all `n > 3000`
-- by proving `2 * Real.sqrt n * Real.log (2 * n) < n`, and splits explicit witness
-- existence 50/50 by parity of `n`.

namespace OMA.R_oeis_a237203_R1_H2_R2

open OMA.S_oeis_a237203

private lemma two_mul_sqrt_mul_log_lt (n : ℕ) (hn : 3000 < n) :
    2 * Real.sqrt (n : ℝ) * Real.log (2 * (n : ℝ)) < (n : ℝ) := by
  have hnR : (3001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  -- Since (n : ℝ) = √n * √n, it suffices to show 2 * log(2n) < √n.
  -- Use log(x) ≤ x - 1 applied to x = (2n)^(1/4) / c, or simpler:
  -- For any y > 0, log y = 4 * log (y^(1/4)) ≤ 4 * (y^(1/4) - 1) < 4 * y^(1/4).
  -- Actually even simpler without fractional powers:
  -- log(2n) = log(2) + 2 * log(√n) = log(2) + 4 * log(√(√n)).
  -- Better: log(2 * n) = log(2 * √n * √n) = log(2) + 2 * log(√n),
  -- and log(u) ≤ u - 1 applied to u = √(√n) / 2 gives log(√(√n)) ≤ √(√n)/2 - 1 + log 2!
  -- Wait: log(t) ≤ t - 1 for t = √n / 10 gives log(√n) - log 10 ≤ √n / 10 - 1,
  -- and 2 * log(√n) + log 2 ≤ √n / 5 + 2 * log 10 + log 2 - 2.
  -- Since log 10 < 10/4? No, log 2 < 1, log 10 = log(2*5) < ... even cleaner:
  -- log(2 * n) = log(2 * n / 1000) + log 1000? Even simpler:
  -- Let s := √n, so s ≥ √3001 > 54.
  have hs54 : (54 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  -- Apply `Real.log_le_sub_one_of_pos` to `u = √(√n) / 2`? No, apply to `u = s / 16`:
  -- Wait: `2 * log(2 * s^2) = 2 * log 2 + 4 * log s`.
  -- For `s > 54`, we want `2 * log 2 + 4 * log s < s`, i.e., `log(4 * s^4) < s`?
  -- No: `Real.log_le_sub_one_of_pos` on `t = (2 * n) ^ (1 / 4)`? Wait: `√(√(2 * n))`!
  set r := Real.sqrt (Real.sqrt (2 * (n : ℝ)))
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 h2n_pos)
  have hr4 : r ^ 4 = 2 * (n : ℝ) := by
    have h1 : r ^ 2 = Real.sqrt (2 * (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (2 * (n : ℝ))) ^ 2 := by rw [h1]
      _ = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
  have hlog : Real.log (2 * (n : ℝ)) = 4 * Real.log r := by
    rw [← hr4, Real.log_pow]
    ring
  -- Now `Real.log r ≤ r - 1` gives `2 * Real.log (2 * n) ≤ 8 * (r - 1) < 8 * r`.
  -- Check if `8 * r < √n`, i.e., `64 * r^2 < n`, i.e., `4096 * (2 * n) < n^2`, i.e., `8192 < n`!
  -- For `3001 ≤ n ≤ 8192`, `r / 2` gives `Real.log (r / 2) ≤ r / 2 - 1` so `Real.log r ≤ r / 2 - 1 + log 2`!
  -- Since `log 2 < 0.7 < 1` (in fact `Real.log 2 ≤ 1 - 1/2`? No, `log(1/2) ≤ 1/2 - 1 = -1/2` is wrong direction;
  -- `log 2 = 2 * log (√2) ≤ 2 * (√2 - 1) < 2 * (1.42 - 1) = 0.84`!
  -- Wait: `log (r / 2) ≤ r / 2 - 1` → `log r ≤ r / 2 - 1 + log 2 ≤ r / 2 - 1 + 0.84 = r / 2 - 0.16 < r / 2`!
  -- Then `2 * log (2n) = 8 * log r < 4 * r`!
  -- And `4 * r < √n ↔ 16 * r^2 < n ↔ 256 * (2 * n) < n^2 ↔ 512 < n`, which holds for ALL `n > 3000`!!
  have hlog2 : Real.log 2 < 1 := by
    have hsqrt2 : Real.sqrt 2 < (3 / 2 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hl : Real.log 2 = 2 * Real.log (Real.sqrt 2) := by
      have := Real.log_pow (Real.sqrt 2) 2
      rw [h2] at this
      push_cast at this
      linarith
    have hle := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
    linarith
  have hlogr : Real.log r < r / 2 := by
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r / 2 by positivity)
    rw [Real.log_div hr_pos.ne' (by norm_num)] at hle
    linarith
  have h4r : 4 * r < Real.sqrt (n : ℝ) := by
    have hsq1 : (4 * r) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]
      have hr2 : r ^ 2 = Real.sqrt (2 * (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq2 : (16 * Real.sqrt (2 * (n : ℝ))) ^ 2 < (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h2n_pos.le]
        nlinarith
      have h16 : 16 * Real.sqrt (2 * (n : ℝ)) < (n : ℝ) := by
        nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
      calc (4 * r) ^ 2 = 16 * r ^ 2 := by ring
        _ = 16 * Real.sqrt (2 * (n : ℝ)) := by rw [hr2]
        _ < (n : ℝ) := h16
    nlinarith [hr_pos, hsq_pos]
  have h2log : 2 * Real.log (2 * (n : ℝ)) < Real.sqrt (n : ℝ) := by
    linarith
  calc 2 * Real.sqrt (n : ℝ) * Real.log (2 * (n : ℝ))
      = Real.sqrt (n : ℝ) * (2 * Real.log (2 * (n : ℝ))) := by ring
    _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_lt_mul_of_pos_left h2log hsq_pos
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

/-- For every even `n > 3000`, there exists `k > 0` below `√n · log(2n)` with
    `φ(k) · φ(n - k)` a perfect square. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → Even n →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      IsSquare (Nat.totient k * Nat.totient (n - k))

/-- For every odd `n > 3000`, there exists `k > 0` below `√n · log(2n)` with
    `φ(k) · φ(n - k)` a perfect square. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → Odd n →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      IsSquare (Nat.totient k * Nat.totient (n - k))

theorem main : H1 → H2 → OMA.R_oeis_a237203_R1.H2 := by
  intro h1 h2 n hn
  have hw : ∃ k : ℕ, 0 < k ∧ (k : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      IsSquare (Nat.totient k * Nat.totient (n - k)) := by
    rcases Nat.even_or_odd n with hev | hod
    · exact h1 n hn hev
    · exact h2 n hn hod
  rcases hw with ⟨k, hk_pos, hk_lt, hsq⟩
  have h2k_lt : 2 * k < n := by
    have hbd := two_mul_sqrt_mul_log_lt n hn
    have h2kR : (2 * k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h2kR
  have hmem : k ∈ {k : ℕ | 0 < k ∧ 2 * k < n ∧ IsSquare (Nat.totient k * Nat.totient (n - k))} :=
    ⟨hk_pos, h2k_lt, hsq⟩
  have hle : a n ≤ k := Nat.sInf_le hmem
  have hleR : (a n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  linarith

end OMA.R_oeis_a237203_R1_H2_R2
