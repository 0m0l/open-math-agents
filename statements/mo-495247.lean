import Mathlib
/-! # Morphisms linking Popescu’s Noncommutative Disc Algebra and the Noncommutative Torus
https://mathoverflow.net/questions/495247
-/
namespace OMA.S_mo_495247
open scoped BigOperators
def RowBound {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : Fin n → H →ₗᵢ[ℂ] H) : Prop :=
  ∀ x : H, ∑ i, ‖(ContinuousLinearMap.adjoint (V i).toContinuousLinearMap) x‖ ^ 2 ≤ ‖x‖ ^ 2

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (θ : Fin n → Fin n → ℝ), (∀ i j, θ i j = -θ j i) →
    ¬ ∃ V : Fin n → H →ₗᵢ[ℂ] H, RowBound V ∧ ∀ i j x,
      V i (V j x) = Complex.exp (2 * Real.pi * Complex.I * θ i j) • V j (V i x) := by sorry
end OMA.S_mo_495247
