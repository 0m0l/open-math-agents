import Mathlib

/-!
# Singularities of the total space of a torsion-free coherent sheaf

Source: https://mathoverflow.net/questions/261719

The question asks which singularities can occur in the full relative spectrum
of the symmetric algebra of the dual of a torsion-free coherent sheaf over a
smooth complex algebraic variety. Every finite type complex singularity can
occur, where singularity types are taken up to smooth equivalence. In fact,
an open subscheme of such a total space admits a smooth projection with a
section onto any given affine finite type complex scheme.

On the affine base Spec R, the module E denotes its associated sheaf.
Finite presentation expresses coherence on this Noetherian base. The
relative spectrum is Spec (SymmetricAlgebra R (Module.Dual R E)), with
structure map induced by the coefficient inclusion from R. A smooth
projection with a section realizes the smooth equivalence at every point.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_261719

noncomputable section

def RealizedSingularityTypes (B : Type) [CommRing B] : Prop :=
  ∃ (R : CommRingCat) (complexAlgebra : Algebra ℂ R),
    letI := complexAlgebra
    IsDomain R ∧ Algebra.Smooth ℂ R ∧
      ∃ E : ModuleCat R,
        Module.FinitePresentation R E ∧ Module.IsTorsionFree R E ∧
        ∃ (W : Scheme)
          (openInTotal : W ⟶ Spec (CommRingCat.of (SymmetricAlgebra R (Module.Dual R E))))
          (projection : W ⟶ Spec (CommRingCat.of B))
          (sectionMap : Spec (CommRingCat.of B) ⟶ W),
          IsOpenImmersion openInTotal ∧ Smooth projection ∧ sectionMap ≫ projection = 𝟙 _

theorem main :
    ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B],
      RealizedSingularityTypes B := by
  sorry

end

end OMA.S_mo_261719
