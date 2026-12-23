import OMAStatements.S_mo_244810
import Mathlib

open MvPolynomial OMA.S_mo_244810

private lemma key (x y : ℂ) (h1 : 5 * x ^ 4 + 3 * x ^ 2 * y ^ 2 = 0)
    (h2 : 5 * y ^ 4 + 2 * x ^ 3 * y = 0) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 4 = 0 := by linear_combination h2 / 5
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · exfalso
    have a : 5 * x ^ 2 + 3 * y ^ 2 = 0 := by
      have : x ^ 2 * (5 * x ^ 2 + 3 * y ^ 2) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx)
    have hy : y ≠ 0 := by
      rintro rfl
      exact hx (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination a / 5))
    have b : 5 * y ^ 3 + 2 * x ^ 3 = 0 := by
      have : y * (5 * y ^ 3 + 2 * x ^ 3) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left hy
    have : 3233 * y ^ 6 = 0 := by
      linear_combination (-125 : ℂ) * (2 * x ^ 3 - 5 * y ^ 3) * b
        + 4 * (25 * x ^ 4 - 15 * x ^ 2 * y ^ 2 + 9 * y ^ 4) * a
    exact hy (pow_eq_zero_iff (n := 6) (by norm_num) |>.mp (by linear_combination this / 3233))

theorem OMA.solution : type_of% @OMA.S_mo_244810.main := by
  refine ⟨fun i => ?_, fun p => ?_⟩
  · fin_cases i <;>
      simp [f, jac, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow] <;> ring
  · simp only [f, jac, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
    simp
    constructor
    · rintro ⟨-, h1, h2, -, h4, -⟩
      obtain ⟨hx, hy⟩ := key _ _ h1 h2
      exact ⟨hx, hy, by simpa using h4⟩
    · rintro ⟨hx, hy, hzu⟩
      rcases hzu with h | h <;> simp [hx, hy, h]
