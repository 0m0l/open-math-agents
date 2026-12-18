import OMAStatements.S_mo_236172
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  set c := C 1
  set t : ℝ := 1 / (4 * (c ^ 2 + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    rw [ht]; apply one_div_le_one_div_of_le (by norm_num); nlinarith [sq_nonneg c]
  set a := Real.sqrt (1 - t ^ 2)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by nlinarith)
  have ha2 : a ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha1 : a ≤ 1 := by nlinarith
  have hah : 1 / 2 ≤ a := by nlinarith
  have h := hC a t ha0 ht0
  have hd : Real.sqrt (a ^ 2 + t ^ 2) = 1 := by rw [ha2]; simp
  rw [hd] at h
  have hl : 0 ≤ Real.sqrt (2 * (a + t)) := Real.sqrt_nonneg _
  have hpos : 0 < c := by
    by_contra hc; push Not at hc
    have : c * Real.sqrt (a * t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg _)
    have : 0 < Real.sqrt (2 * (a + t)) := Real.sqrt_pos.2 (by positivity)
    linarith
  have h2 := pow_le_pow_left₀ hl h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  have : c ^ 2 * (a * t) ≤ c ^ 2 * t := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c); nlinarith
  have hct : c ^ 2 * t < 1 / 4 := by
    rw [ht]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith
