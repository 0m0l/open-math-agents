import Mathlib

/-!
# Failure of tensorization for the squared-log inequality
Source: https://mathoverflow.net/questions/462606

The asker wants to know whether the squared-log inequality on uniform two-point
spaces passes to the sum of their coordinate operators on the product space.
It does not. The coordinates are indexed by Fin n and Bool labels the two points.
The logarithm uses the probability L² norm. The overall uniform weights have
been canceled from both sides of each inequality. The local hypothesis uses
nonnegative functions and extends the summand at zero by zero, while the product
counterexample uses strictly positive values.

This answers the implication about the sum. The questions about possible
hypercontractivity methods and a continuous limit are left open here.
The supplied comments and answers give no solution.
-/

namespace OMA.S_mo_462606

noncomputable def probabilityNorm {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  Real.sqrt ((∑ x, f x ^ 2) / Fintype.card α)

noncomputable def squaredLogSum {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ x, (f x * Real.log (f x / probabilityNorm f)) ^ 2

def coordinateAction {n : ℕ} (B : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ))
    (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  B (fun b => f (Function.update x i b)) (x i)

theorem main :
    ∃ (n : ℕ) (B : Fin n → (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)),
      (∀ i (g : Bool → ℝ), (∀ b, 0 ≤ g b) →
        squaredLogSum g ≤ ∑ b, g b * B i g b) ∧
      ∃ f : (Fin n → Bool) → ℝ, (∀ x, 0 < f x) ∧
        (∑ x, f x * ∑ i, coordinateAction (B i) i f x) < squaredLogSum f := by
  sorry

end OMA.S_mo_462606
