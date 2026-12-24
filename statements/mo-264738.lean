import Mathlib

namespace OMA.S_mo_264738

/-- Equivalence of the nonlinear vector equation `Ax + b + C x^{\circ -1} = 0`
(with `C = diag(c)` and `x_i ≠ 0`) with its quadratic Hadamard form
`x ∘ (Ax) + diag(b) x + c = 0` and its matrix form `(Xᵀ A X + Xᵀ B + C) 1_n = 0`,
together with the explicit closed-form solution when `A = diag(a)` is positive diagonal. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b c x : Fin n → ℝ),
      (∀ i, x i ≠ 0) →
      (A.mulVec x + b + (Matrix.diagonal c).mulVec (fun i => (x i)⁻¹) = 0 ↔
        (fun i => x i * A.mulVec x i) + (Matrix.diagonal b).mulVec x + c = 0) ∧
      ((fun i => x i * A.mulVec x i) + (Matrix.diagonal b).mulVec x + c = 0 ↔
        ((Matrix.diagonal x).transpose * A * Matrix.diagonal x +
          (Matrix.diagonal x).transpose * Matrix.diagonal b + Matrix.diagonal c).mulVec (fun _ => 1) = 0)) ∧
    (∀ (n : ℕ) (a b c : Fin n → ℝ),
      (∀ i, 0 < a i) → (∀ i, c i ≠ 0) → (∀ i, 4 * a i * c i ≤ b i ^ 2) →
      ∃ x : Fin n → ℝ, (∀ i, x i ≠ 0) ∧
        (Matrix.diagonal a).mulVec x + b + (Matrix.diagonal c).mulVec (fun i => (x i)⁻¹) = 0) := by
  sorry

end OMA.S_mo_264738
