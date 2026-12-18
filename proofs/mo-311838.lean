import OMAStatements.S_mo_311838
import Mathlib

/-!
Proof of mo-311838. The characteristic polynomial of `[[0, a], [b, 0]]` is `X² - C (a b)`. If
`2 ≠ 0`, take `a = b = 1`: `X² - 1` is separable. If `2 = 0`, the derivative `2 X` vanishes, so a
separable `X² - C (ab)` would be coprime to `0`, i.e. a unit, which a monic quadratic is not.
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_311838.main := by
  intro k _
  have hcp : ∀ a b : k, Matrix.charpoly !![0, a; b, 0] = X ^ 2 - C (a * b) := by
    intro a b
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, C_mul] <;> ring
  constructor
  · rintro ⟨a, b, ha, hb, hsep⟩ h2
    rw [hcp] at hsep
    have hd : derivative (X ^ 2 - C (a * b) : k[X]) = 0 := by
      simp
      rw [one_add_one_eq_two, ← map_ofNat C 2, h2, map_zero]
    have hunit : IsUnit (X ^ 2 - C (a * b) : k[X]) := by
      rw [Separable, hd] at hsep
      exact isCoprime_zero_right.1 hsep
    have := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_X_pow_sub_C] at this
    norm_num at this
  · intro h2
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [hcp, mul_one]
    exact separable_X_pow_sub_C 1 (by exact_mod_cast h2) one_ne_zero
