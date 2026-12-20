import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
A criterion on the projective quotient itself, including points with several
orbits over them. Use the graded invariant section ring from the question
as A, with its original grading. The test only uses homogeneous fractions
of the same degree with denominator outside the point. In particular the
dimension in the test is the local dimension of the quotient, not the
dimension of the source minus that of a generic orbit.

Smooth point is understood in the nonsingular sense (regular local ring),
as for varieties over an algebraically closed field. No assertion about
geometric smoothness over an imperfect field is intended.
-/

namespace OMA.S_mo_294113

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum IsLocalRing

theorem main :
    ∀ (A σ : Type) [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
      (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : ProjectiveSpectrum 𝒜),
      let B := HomogeneousLocalization.AtPrime 𝒜
        (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
      IsRegularLocalRing ((Proj.structureSheaf 𝒜).presheaf.stalk x) ↔
        IsNoetherianRing B ∧
          Module.finrank (ResidueField B) (CotangentSpace B) = ringKrullDim B := by
  sorry

end OMA.S_mo_294113
