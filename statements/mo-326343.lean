import Mathlib

namespace OMA.S_mo_326343

open AlgebraicGeometry CategoryTheory

abbrev planeGrading := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ

noncomputable instance planeGradedAlgebra : GradedAlgebra planeGrading :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev P2 : Scheme := Proj planeGrading

noncomputable def planeOverComplex : P2 ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero planeGrading ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' planeGrading).comp MvPolynomial.C))

/--
[MO 326343](https://mathoverflow.net/questions/326343) asks whether an injective
morphism from a connected complex curve to the projective plane has locally
closed image on scheme points. The answer is yes. The target is the Proj of
the polynomial ring in three variables with their standard degree-one
grading. Its structure map comes from the inclusion of the constants into
the degree-zero subring. Over the spectrum of a field, the only fiber of the
structure morphism is the source scheme itself, so its dimension is expressed
by `topologicalKrullDim X = 1`.

[abx's comment](https://mathoverflow.net/questions/326343#comment814787_326343)
suggests showing that the image misses only finitely many closed points of
its closure. The proof uses the finite-type dimension theorem and Chevalley's
theorem, as in Stacks Project tags [00P0](https://stacks.math.columbia.edu/tag/00P0)
and [054K](https://stacks.math.columbia.edu/tag/054K).
-/
theorem main :
    ∀ (X : Scheme) [ConnectedSpace X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p] [QuasiCompact p],
      topologicalKrullDim X = 1 →
      ∀ (f : X ⟶ P2), f ≫ planeOverComplex = p →
        Function.Injective f → IsLocallyClosed (Set.range f) := by
  sorry

end OMA.S_mo_326343
