import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The converse to the second Whitehead lemma with trivial coefficients

https://mathoverflow.net/questions/222671

This is the proposed implication from vanishing of second Lie algebra cohomology
with trivial coefficients to semisimplicity. Vanishing says that each alternating
bilinear Chevalley–Eilenberg 2-cocycle is a coboundary.
-/

namespace OMA.S_mo_222671

def secondCohomologyVanishes (k : Type) (L : Type) [Field k] [LieRing L]
    [LieAlgebra k L] : Prop :=
  ∀ b : L →ₗ[k] L →ₗ[k] k, (∀ x, b x x = 0) →
    (∀ x y z, b ⁅x, y⁆ z + b ⁅y, z⁆ x + b ⁅z, x⁆ y = 0) →
    ∃ f : L →ₗ[k] k, ∀ x y, b x y = f ⁅x, y⁆

theorem main : ∀ (k : Type) (L : Type) [Field k] [IsAlgClosed k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L],
    secondCohomologyVanishes k L → LieAlgebra.IsSemisimple k L := by
  sorry

end OMA.S_mo_222671
