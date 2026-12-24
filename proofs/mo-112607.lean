import OMAStatements.S_mo_112607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_112607.main := by
  refine ⟨?_, ⟨⟨2, by norm_num⟩, ⟨3, by norm_num⟩⟩, ?_, ?_⟩
  · intro p hp a ha
    constructor
    · rintro ⟨k, hk⟩
      have hp' : (5:ℤ) ≤ p := by exact_mod_cast hp
      by_contra h
      have hk0 : k ≠ 0 := by
        rintro rfl; exact h (by simpa using hk)
      have h1 : 1 ≤ k^2 := by
        have := sq_pos_of_ne_zero hk0; omega
      have h2 : (p:ℤ)^2 ≤ a^2 := by
        rw [hk, mul_pow]
        exact le_mul_of_one_le_right (sq_nonneg _) h1
      nlinarith
    · rintro rfl; exact dvd_zero _
  · intro p
    have hs : ((Real.sqrt p : ℝ) : ℂ)^2 = (p:ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      simp
    refine ⟨Complex.I * (Real.sqrt p : ℂ), -(Complex.I * (Real.sqrt p : ℂ)), by ring, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (-(Real.sqrt p : ℂ)^2) * Complex.I_sq + hs
    · linear_combination ((Real.sqrt p : ℂ)^2) * Complex.I_sq - hs
    · linear_combination ((Real.sqrt p : ℂ)^2) * Complex.I_sq - hs
    · simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    · simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  · intro p N
    rw [Int.modEq_iff_dvd]
    have : (p:ℤ) + 1 - N = (1 - N) + p := by ring
    rw [this, dvd_add_self_right]
