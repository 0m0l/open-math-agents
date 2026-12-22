import Mathlib.Computability.RE

/-!
# Decidability of a structured system of integer constraints

Source: https://mathoverflow.net/questions/156457
Credit: @gabrielmontufar

The input supplies the affine coefficients for f and the g_i. Each
integer is encoded as the difference of a pair of natural numbers.
The number of rows g_i is the dimension. Short coefficient lists
implicitly supply zeros, and extra coefficients are ignored. Rational
coefficients reduce to integer coefficients by clearing denominators.
-/

namespace OMA.S_mo_156457

abbrev SignedCoefficient := ℕ × ℕ

def decode (c : SignedCoefficient) : ℤ := (c.1 : ℤ) - (c.2 : ℤ)

/-- Constant of f, coefficient of k, coefficients of r and l in f,
and the affine constant and l-coefficients of each g_i. -/
abbrev Coefficients :=
  SignedCoefficient × SignedCoefficient × List SignedCoefficient ×
    List SignedCoefficient × List (SignedCoefficient × List SignedCoefficient)

def dot {n : ℕ} (weights : List SignedCoefficient) (values : Fin n → ℤ) : ℤ :=
  (List.zipWith (fun c v => decode c * v) weights (List.ofFn values)).sum

def Feasible (input : Coefficients) : Prop :=
  let (constant, kWeight, rWeights, lWeights, rows) := input
  ∃ (a r l : Fin rows.length → ℤ) (k : ℤ),
    (List.ofFn a).sum ≤ k ∧
    (∀ i, 0 ≤ a i ∧ 0 ≤ r i ∧ r i ≤ a i * l i) ∧
    decode constant + decode kWeight * k + dot rWeights r + dot lWeights l =
      (List.ofFn fun i : Fin rows.length =>
        let row := rows.get i
        a i * (decode row.1 + dot row.2 l)).sum

theorem main : ComputablePred Feasible := by
  sorry

end OMA.S_mo_156457
