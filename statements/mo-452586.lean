import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# An inner-orbit generation criterion for the injective envelope

Source: https://mathoverflow.net/questions/452586

Scope: Question 2. The sufficient property is that the embedded algebra contains
isometries with orthogonal ranges, with respect to the unit of the envelope. This
property implies that the embedded algebra contains the unit. As in the source,
we identify the original algebra with its image under the canonical embedding.
The result holds for any unital ambient C*-algebra, hence for the injective
envelope without any extra assumption on that envelope. The orbit below uses
Mathlib's inner *-automorphisms.
-/

namespace OMA.S_mo_452586

universe u

/-- Images of elements of the embedded algebra under all inner automorphisms. -/
def innerOrbit {B : Type*} [CStarAlgebra B] (A : NonUnitalStarSubalgebra ℂ B) : Set B :=
  {x | ∃ u : unitary B, ∃ a ∈ A, x = Unitary.conjStarAlgAut ℂ B u a}

/-- The embedded algebra contains two isometries with orthogonal ranges,
using the unit of the ambient algebra. -/
def hasOrthogonalIsometries {B : Type*} [CStarAlgebra B]
    (A : NonUnitalStarSubalgebra ℂ B) : Prop :=
  ∃ s ∈ A, ∃ t ∈ A, star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0

/-- The condition suffices in every unital ambient C*-algebra, in particular for the
canonical image in the injective envelope. This addresses Question 2. -/
theorem main :
    ∀ {B : Type u} [CStarAlgebra B] (A : NonUnitalStarSubalgebra ℂ B),
      hasOrthogonalIsometries A →
        (StarAlgebra.adjoin ℂ (innerOrbit A)).topologicalClosure = ⊤ := by
  sorry

end OMA.S_mo_452586
