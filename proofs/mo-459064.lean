import OMAStatements.S_mo_459064
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.NormNum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  let z : ℂ := 2 + Complex.I
  have hz_re : z.re = 2 := by simp [z]
  have hz_im : z.im = 1 := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [hz_re] at this
  have hzz_re : (z + z).re = 4 := by simp [z]; norm_num
  have hzz_im : (z + z).im = 2 := by simp [z]; norm_num
  have hzz_ne : z + z ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [hzz_re] at this
  have hden : ‖z‖ * Real.sin (Complex.arg z) + ‖z‖ * Real.sin (Complex.arg z) ≠ 0 := by
    rw [Complex.norm_mul_sin_arg, hz_im]
    norm_num
  have hspec := h z z hz_ne hz_ne hzz_ne hden
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hz_re, hz_im] at hspec
  have hnorm_ne : ‖z + z‖ ≠ 0 := norm_ne_zero_iff.mpr hzz_ne
  have htan : Real.tan (Complex.arg (z + z)) = 1 / 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 : (‖z + z‖ * Real.sin (Complex.arg (z + z))) /
        (‖z + z‖ * Real.cos (Complex.arg (z + z))) =
        Real.sin (Complex.arg (z + z)) / Real.cos (Complex.arg (z + z)) :=
      mul_div_mul_left _ _ hnorm_ne
    rw [← h1, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg, hzz_im, hzz_re]
    norm_num
  rw [htan] at hspec
  norm_num at hspec
