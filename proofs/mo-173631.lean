import OMAStatements.S_mo_173631
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173631.main := by
  have dense : ∀ x y : ℝ, x < y →
      ∃ r : ℚ, 0 < r ∧ x < Real.log (r : ℝ) ∧ Real.log (r : ℝ) < y := by
    intro x y hxy
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr hxy)
    have hr : (0 : ℝ) < (r : ℝ) := (Real.exp_pos x).trans h1
    exact ⟨r, by exact_mod_cast hr, (Real.lt_log_iff_exp_lt hr).mpr h1,
      (Real.log_lt_iff_lt_exp hr).mpr h2⟩
  refine ⟨?_, dense, ?_⟩
  · intro r s hr hs
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Rat.cast_mul, Real.log_mul hr' hs']
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨r, hr, h1, _⟩ := dense 0 1 one_pos
      obtain ⟨k, hk⟩ := hc r hr
      rw [hk, mul_zero] at h1
      exact lt_irrefl _ h1
    have hpos : 0 < |c| := abs_pos.mpr hc0
    obtain ⟨r, hr, h1, h2⟩ := dense 0 |c| hpos
    obtain ⟨k, hk⟩ := hc r hr
    have h3 : |(k : ℝ)| * |c| < 1 * |c| := by
      rw [← abs_mul, ← hk, abs_of_pos h1, one_mul]
      exact h2
    have h4 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 hpos.le
    have h5 : |k| < 1 := by exact_mod_cast h4
    have h6 : k = 0 := Int.abs_lt_one_iff.mp h5
    rw [hk, h6, Int.cast_zero, zero_mul] at h1
    exact lt_irrefl _ h1
