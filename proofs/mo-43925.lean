import OMAStatements.S_mo_43925
import Mathlib

open MvPolynomial OMA.S_mo_43925

private lemma alg {K : Type*} [Field K] (h2 : (2 : K) = 0) (x y : K) :
    (x ^ 5 + y ^ 5 + x * y + (x * y) ^ 2 = 0 ∧
      5 * x ^ 4 + y + 2 * (x * y * y) = 0 ∧ 5 * y ^ 4 + x + 2 * (x * y * x) = 0) ↔
    (x = 0 ∧ y = 0 ∨ x ^ 5 = 1 ∧ y = x ^ 4) := by
  constructor
  · rintro ⟨hF, hx, -⟩
    have hy : y = x ^ 4 := by linear_combination hx + (-3 * x ^ 4 - x * y ^ 2) * h2
    subst hy
    have : x ^ 10 * (x ^ 5 + 1) ^ 2 = 0 := by linear_combination hF + (x ^ 15 - x ^ 5) * h2
    rcases mul_eq_zero.1 this with h | h
    · have hx0 : x = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
      left; subst hx0; simp
    · have h' : x ^ 5 + 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
      right; exact ⟨by linear_combination h' - h2, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h5, rfl⟩)
    · simp
    · refine ⟨?_, ?_, ?_⟩
      · linear_combination (x ^ 15 + x ^ 10 + 3 * x ^ 5 + 3 + x ^ 5 + 1) * h5 + (2 + x ^ 5 - x ^ 10) * h2
      · linear_combination (3 * x ^ 4 + x ^ 9) * h2
      · linear_combination (5 * x * (x ^ 10 + x ^ 5 + 1) + 2 * x) * h5 + 4 * x * h2

theorem OMA.solution : type_of% @OMA.S_mo_43925.main := by
  intro K _ _ p
  simpa [f, pderiv_X] using alg CharTwo.two_eq_zero (p 0) (p 1)
