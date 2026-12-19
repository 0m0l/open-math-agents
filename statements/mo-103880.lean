import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/103880/when-is-the-inverse-diagonally-dominant
Credit: @kent234535

A row-specific certificate for the original question about sufficient
conditions on a real matrix with arbitrary signs. Each certificate is a
finite system of linear inequalities involving coefficients of the input
matrix alone. A different nonnegative vector can be supplied for each row.
-/

namespace OMA.S_mo_103880

open scoped BigOperators

noncomputable def offDiagAbs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) : ℝ :=
  if k = j then 0 else |A k j|

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
    (∀ i : Fin n, ∃ w : Fin n → ℝ, w i = 0 ∧ (∀ j, 0 ≤ w j) ∧
      (∑ j, offDiagAbs A i j * w j) ≤ 1 ∧
      ∀ k, k ≠ i → 1 + (∑ j, offDiagAbs A k j * w j) ≤ |A k k| * w k) →
    ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, |A⁻¹ i j|) ≤ |A⁻¹ i i| := by sorry

end OMA.S_mo_103880
