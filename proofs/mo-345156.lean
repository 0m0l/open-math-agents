import OMAStatements.S_mo_345156
import Mathlib

open OMA.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  dsimp [OMA.S_mo_345156.f]
  constructor
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ 2)
    fun_prop
  constructor
  · intro x y
    constructor
    · convert ((hasDerivAt_pow 2 x).add_const (y^2)).fun_pow 2 using 1 <;> norm_num [pow_succ] <;> (try ext) <;> ring
    · convert ((hasDerivAt_pow 2 y).const_add (x^2)).fun_pow 2 using 1 <;> norm_num [pow_succ] <;> (try ext) <;> ring
  constructor
  · intro x y
    refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
    · constructor
      · intro h
        have hz : x^2 + y^2 = 0 := by nlinarith
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl, rfl⟩
        norm_num
    · intro h
      nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + (x^2+y^2) by positivity)]
    · intro h
      nlinarith
  constructor
  · intro x y
    constructor
    · intro h
      by_cases hs : x^2 + y^2 = 0
      · exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
      · norm_num [mul_eq_zero, hs] at h
        exact h
    · rintro ⟨rfl, rfl⟩
      norm_num
  have h (x : ℝ) : deriv (fun t : ℝ => (t^2)^2) x = 4*x^3 := by
    convert ((hasDerivAt_pow 2 x).fun_pow 2).deriv using 1 <;> norm_num <;> ring
  have hh := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).deriv
  constructor <;> simpa [h] using hh
