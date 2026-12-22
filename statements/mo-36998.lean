import Mathlib
/-! # Ordering of completely bounded maps
Source: https://mathoverflow.net/questions/36998

A criterion for the special case A = ℂ and H = ℂ^d: the difference
of two complex-linear maps is completely positive exactly when its value at 1
is positive. Amplifications are written as block matrices.
-/
namespace OMA.S_mo_36998
open scoped ComplexOrder
def CompletelyPositive {d : ℕ} (L : ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.PosSemidef →
    Matrix.PosSemidef (fun (i j : Fin n × Fin d) => L (M i.1 j.1) i.2 j.2)
theorem main : ∀ (d : ℕ) (T S : ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
    CompletelyPositive (T - S) ↔ ((T - S) 1).PosSemidef := by sorry
end OMA.S_mo_36998
