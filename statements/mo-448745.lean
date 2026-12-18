import Mathlib

namespace OMA.S_mo_448745

open scoped lp

noncomputable abbrev H := ℓ²(ℕ, ℂ)

/-- A von Neumann algebra is finite if every isometry in it is unitary. -/
def IsFinite (A : VonNeumannAlgebra H) : Prop :=
  ∀ v : A.toStarSubalgebra, star v * v = 1 → v * star v = 1

/-- A finite von Neumann algebra can be Banach isomorphic to all bounded
operators on the infinite-dimensional separable complex Hilbert space. -/
theorem main :
    ∃ A : VonNeumannAlgebra H, IsFinite A ∧
      Nonempty (A.toStarSubalgebra ≃L[ℂ] (H →L[ℂ] H)) := by sorry

end OMA.S_mo_448745
