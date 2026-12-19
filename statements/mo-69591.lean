import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Homeomorph.Defs

/-!
# MathOverflow 69591 — Branch cuts of `GL_n^+(ℝ)` / `SO(3)`

For `SO(3)`, the locus `C = { A ∈ SO(3) | tr(A) = -1 }` is a closed branch cut whose elements
are precisely the rotations having `-1` as an eigenvalue (equivalently, the `180°` rotations).
Via the Cayley transform `A ↦ (A - I)(A + I)⁻¹` and its inverse `S ↦ (I + S)(I - S)⁻¹`,
the complement `SO(3) \ C` is homeomorphic to the 3-dimensional real vector space of
skew-symmetric `3 × 3` matrices `≃ₜ (Fin 3 → ℝ)`, hence is contractible (in particular
connected and simply connected).
-/

namespace OMA.S_mo_69591

open Matrix

/-- The trace `-1` branch cut inside `SO(3)`. -/
def branchCut : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  { A | Matrix.trace A.1 = -1 }

/-- The trace `-1` locus `branchCut` in `SO(3)` is closed, consists precisely of the elements of
`SO(3)` admitting `-1` as an eigenvalue, and its complement is homeomorphic to `ℝ^3`
(hence contractible, connected, and simply connected). -/
theorem main :
    IsClosed branchCut ∧
    (∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      A ∈ branchCut ↔ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A.1 *ᵥ v = -v) ∧
    Nonempty ({ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } ≃ₜ (Fin 3 → ℝ)) := by
  sorry

end OMA.S_mo_69591
