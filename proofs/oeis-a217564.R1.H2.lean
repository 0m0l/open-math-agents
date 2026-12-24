import OMAReductions.R_oeis_a217564_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a217564_R1.H2 := by
  intro C
  by_contra h
  push Not at h
  have tel : ∀ k, Nat.primeCounting (2 ^ k) ≤ C * k := fun k => by
    induction k with
    | zero => simp [Nat.primeCounting_one]
    | succ k ih =>
      have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; simp
      have := h (2 ^ (k + 1))
      rw [h2] at this
      rw [Nat.mul_succ]
      omega
  obtain ⟨j, hj⟩ : ∃ j, j = 16 * (C + 1) := ⟨_, rfl⟩
  have h1 : j ^ 4 < (2 ^ j) ^ 4 := Nat.pow_lt_pow_left j.lt_two_pow_self (by norm_num)
  have h3 : 4 * j + 1 + C * (4 * j) * (4 * j) ≤ j ^ 4 := by
    subst hj
    nlinarith [Nat.zero_le C, Nat.zero_le (C ^ 2), Nat.zero_le (C ^ 3), Nat.zero_le (C ^ 4)]
  have h4 : 2 ^ (4 * j) = (2 ^ j) ^ 4 := by ring
  generalize 4 * j = k at h3 h4
  have A := Chebyshev.psi_ge (2 ^ k)
  have B := Chebyshev.psi_le_primeCounting_mul_log (2 ^ k)
  have hc : (Nat.primeCounting (2 ^ k) : ℝ) ≤ C * k := by exact_mod_cast tel k
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hl1 : Real.log (((2 ^ k : ℕ) : ℝ) + 1) ≤ (k + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show ((2 ^ k : ℕ) : ℝ) + 1 ≤ 2 ^ (k + 1) by
      push_cast
      rw [pow_succ]
      linarith [one_le_pow₀ (n := k) (one_le_two (α := ℝ))])
    rwa [Real.log_pow, Nat.cast_succ] at this
  rw [hl] at B
  have := le_of_mul_le_mul_right (show ((2 ^ k : ℕ) : ℝ) * Real.log 2 ≤ ((k : ℝ) + 1 + C * k * k) * Real.log 2 by
    nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ k * Real.log 2 by positivity)]) l2
  have : 2 ^ k ≤ k + 1 + C * k * k := by exact_mod_cast this
  omega
