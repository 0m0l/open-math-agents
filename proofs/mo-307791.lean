import OMAStatements.S_mo_307791
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem x207_rm_mul (a b : Polynomial ℂ) (h : a * b ≠ 0) :
    rootMultiplicity 0 (a * b) = rootMultiplicity 0 a + rootMultiplicity 0 b :=
  rootMultiplicity_mul h

theorem x207_rm_pow3 (a : Polynomial ℂ) (h : a ≠ 0) :
    rootMultiplicity 0 (a ^ 3) = 3 * rootMultiplicity 0 a := by
  have h2 : a * a ≠ 0 := mul_ne_zero h h
  have h3 : a * a * a ≠ 0 := mul_ne_zero h2 h
  rw [pow_three, ← mul_assoc, rootMultiplicity_mul h3, rootMultiplicity_mul h2]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  rintro ⟨p, q, hq, h⟩
  have hA : (X + 3 : Polynomial ℂ) ≠ 0 := X_add_C_ne_zero 3
  have hB : (X + 27 : Polynomial ℂ) ≠ 0 := X_add_C_ne_zero 27
  have hL : (X + 3 : Polynomial ℂ) ^ 3 * (X + 27) * q ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA) hB) (pow_ne_zero _ hq)
  have hp : p ≠ 0 := by
    rintro rfl
    apply hL
    rw [h]; simp
  rw [h] at hL
  have e := congrArg (rootMultiplicity 0) h
  rw [x207_rm_mul _ _ (h ▸ hL), x207_rm_mul _ _ (mul_ne_zero (pow_ne_zero _ hA) hB),
    x207_rm_pow3 _ hA, x207_rm_pow3 _ hq, x207_rm_mul _ _ hL, x207_rm_pow3 _ hp] at e
  have e1 : rootMultiplicity 0 (X + 3 : Polynomial ℂ) = 0 := by
    rw [rootMultiplicity_eq_zero_iff]; intro h1; exfalso; simp at h1
  have e2 : rootMultiplicity 0 (X + 27 : Polynomial ℂ) = 0 := by
    rw [rootMultiplicity_eq_zero_iff]; intro h1; exfalso; simp at h1
  have e3 : rootMultiplicity 0 (X : Polynomial ℂ) = 1 := by
    simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
  rw [e1, e2, e3] at e
  omega
