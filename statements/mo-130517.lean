import Mathlib

/-!
# Exact simplification in a common number field

Given exact coordinates in a common number field, solve one linear system
for multiplication by (a-b*c)/d and compute the minimal polynomial of its
matrix. The size of the matrix is the degree of that common field.

The degrees of the individual inputs do not specify the answer. Two
integral examples below match the four degrees in the question and yield
outputs of different degrees. Both examples even have integral outputs.

Source: https://mathoverflow.net/questions/130517
Formalization: @manolosake
-/

namespace OMA.S_mo_130517

noncomputable section

def degree (z : ℂ) : ℕ := (minpoly ℚ z).natDegree

def occurs (m : ℕ) : Prop :=
  ∃ a b c d : ℂ, d ≠ 0 ∧
    IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ IsIntegral ℤ c ∧ IsIntegral ℤ d ∧
    degree a = 48 ∧ degree b = 32 ∧ degree c = 24 ∧ degree d = 48 ∧
    IsIntegral ℤ ((a - b*c)/d) ∧ degree ((a - b*c)/d) = m

def matrixMethod : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (n : ℕ) (basis : Module.Basis (Fin n) ℚ K) (a b c d : K), d ≠ 0 →
    let L := Algebra.leftMulMatrix basis
    ∃ M : Matrix (Fin n) (Fin n) ℚ,
      (∀ B, L d * B = L a - L b * L c ↔ B = M) ∧
      minpoly ℚ M = minpoly ℚ ((a-b*c)/d) ∧ (minpoly ℚ M).natDegree ≤ n

theorem main : matrixMethod ∧ occurs 32 ∧ occurs 96 := by
  sorry

end

end OMA.S_mo_130517
