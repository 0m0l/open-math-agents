import Mathlib

namespace OMA.S_mo_481432

open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The two translations pairing opposite edges have length a and meet at 60 degrees. -/
def hexLattice (a : ℝ) : Set Plane :=
  {v | ∃ m n : ℤ,
    v = m • (!₂[a, 0] : Plane) + n • (!₂[a / 2, a * Real.sqrt 3 / 2] : Plane)}

/-- The lift preserves tangent lengths and identifies precisely the lattice translates.
The induced injective immersion is an embedding since the quotient torus is compact. -/
theorem main : ∀ a : ℝ, 0 < a →
    ∃ f : Plane → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ f ∧
      (∀ x v : Plane, ‖fderiv ℝ f x v‖ = ‖v‖) ∧
      (∀ x y : Plane, f x = f y ↔ x - y ∈ hexLattice a) := by sorry

end OMA.S_mo_481432
