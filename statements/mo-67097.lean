import Mathlib

/-!
# The finite-generation locus in the maximal spectrum of a quasi-affine variety

Source: https://mathoverflow.net/questions/67097
Credit: @xstreck1
-/

namespace OMA.S_mo_67097

open AlgebraicGeometry CategoryTheory

/-- The subspace of the maximal spectrum covered by the basic opens where
the localized ring is finitely generated over the ground field. -/
def FiniteGenerationLocus {k A : Type} [Field k] [CommRing A] (c : k →+* A) :
    Set (PrimeSpectrum A) :=
  {p | p.asIdeal.IsMaximal ∧ ∃ f : A, f ≠ 0 ∧ f ∉ p.asIdeal ∧
    ((algebraMap A (Localization.Away f)).comp c).FiniteType}

/-- The source asks equivalently whether the locally Noetherian union V is
Noetherian. We use its Zariski topology as a subspace of the prime spectrum. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (U : Scheme.{0}) (p : U ⟶ Spec (CommRingCat.of k)),
      IsIntegral U → (∀ x : U, IsIntegrallyClosed (U.presheaf.stalk x)) →
      U.IsQuasiAffine → LocallyOfFiniteType p → QuasiCompact p →
      TopologicalSpace.NoetherianSpace (FiniteGenerationLocus ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom) := by
  sorry

end OMA.S_mo_67097
