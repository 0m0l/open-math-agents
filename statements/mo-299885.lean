import Mathlib

/-!
# Morphisms between projective schemes can become constant on specialization

This answers the explicit projective-case question in
<https://mathoverflow.net/questions/299885/do-non-constant-maps-specialize-to-non-constant-maps>.
Both total spaces are projective over the same DVR. The two generic rational points
have distinct images, while the special-fiber morphism factors through a rational point.
-/

namespace OMA.S_mo_299885

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

local instance lineGrading (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) R) :=
  MvPolynomial.gradedAlgebra

/-- The standard total-degree grading of the homogeneous coordinate ring of `ℙ¹_R`. -/
abbrev projectiveLineGrading (R : Type*) [CommRing R] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

/-- The identification of scalars with the degree-zero part. -/
def lineConstants (R : Type*) [CommRing R] : R ≃+* projectiveLineGrading R 0 :=
  RingEquiv.ofBijective
    (show R →+* projectiveLineGrading R 0 from
      { toFun := fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩
        map_one' := Subtype.ext (map_one MvPolynomial.C)
        map_mul' := fun a b ↦ Subtype.ext (map_mul MvPolynomial.C a b)
        map_zero' := Subtype.ext (map_zero MvPolynomial.C)
        map_add' := fun a b ↦ Subtype.ext (map_add MvPolynomial.C a b) })
    ⟨fun _ _ h ↦ MvPolynomial.C_injective (Fin 2) R (congrArg Subtype.val h), fun f ↦
      ⟨f.val.coeff 0, Subtype.ext
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr f.prop)).symm⟩⟩

/-- The standard structural morphism of the projective line over `R`. -/
def projectiveLineOver (R : Type*) [CommRing R] :
    Proj (projectiveLineGrading R) ⟶ Spec (.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (lineConstants R).toRingHom)

/-- The induced morphism on actual scheme-theoretic fibers. -/
def fiberMap {X Y S : Scheme} {f : X ⟶ Y} {g : X ⟶ S} {h : Y ⟶ S}
    (w : f ≫ h = g) (p : S) : g.fiber p ⟶ h.fiber p :=
  pullback.lift (g.fiberι p ≫ f) (g.fiberToSpecResidueField p) (by
    rw [Category.assoc, w]
    exact g.fiber_fac p)

abbrev R := PowerSeries ℚ

abbrev Base := Spec (.of R)

/-- The generic point of the spectrum of the power series DVR. -/
def generic : Base := ⟨⊥, Ideal.isPrime_bot⟩

/-- The closed point of the spectrum of the power series DVR. -/
def special : Base := IsLocalRing.closedPoint R

/-- Over the DVR `ℚ⟦t⟧`, a morphism between projective schemes can send distinct
rational points to distinct points on the generic fiber and be constant on the special fiber. -/
def ProjectiveSpecializationCounterexample : Prop :=
  IsDiscreteValuationRing R ∧
    ∃ (X Y : Scheme) (iX : X ⟶ Proj (projectiveLineGrading R))
      (iY : Y ⟶ Proj (projectiveLineGrading R)) (f : X ⟶ Y),
    IsClosedImmersion iX ∧ IsClosedImmersion iY ∧
    ∃ w : f ≫ (iY ≫ projectiveLineOver R) = iX ≫ projectiveLineOver R,
      (∃ a b : Spec (Base.residueField generic) ⟶ (iX ≫ projectiveLineOver R).fiber generic,
        a ≫ (iX ≫ projectiveLineOver R).fiberToSpecResidueField generic = 𝟙 _ ∧
        b ≫ (iX ≫ projectiveLineOver R).fiberToSpecResidueField generic = 𝟙 _ ∧
        a ≫ fiberMap w generic ≠ b ≫ fiberMap w generic) ∧
      (∃ c : Spec (Base.residueField special) ⟶ (iY ≫ projectiveLineOver R).fiber special,
        c ≫ (iY ≫ projectiveLineOver R).fiberToSpecResidueField special = 𝟙 _ ∧
        fiberMap w special = (iX ≫ projectiveLineOver R).fiberToSpecResidueField special ≫ c)

/-- The negative answer to the original post’s projective-case question. -/
theorem main : ProjectiveSpecializationCounterexample := by
  sorry

end

end OMA.S_mo_299885
