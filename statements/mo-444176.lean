import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Closed immersions into a weighted projective scheme

Source: https://mathoverflow.net/questions/444176

This answers the independently numbered question (2), for the actual weighted projective scheme
over `ℂ`. The criterion uses the inverse images of the coordinate opens and the pullbacks of
their bounded lists of degree-zero monomial fractions. It applies to every source scheme, in
particular to each proper complex scheme in the question.
-/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped BigOperators

namespace OMA.S_mo_444176

abbrev weightedGrading {n : ℕ} (weights : Fin (n + 1) → ℕ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ weights

noncomputable scoped instance {n : ℕ} (weights : Fin (n + 1) → ℕ) :
    GradedAlgebra (weightedGrading weights) := MvPolynomial.weightedGradedAlgebra ℂ weights

noncomputable abbrev coordinate {n : ℕ} (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.X i

abbrev coordinate_degree {n : ℕ} (weights : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    coordinate i ∈ weightedGrading weights (weights i) :=
  MvPolynomial.isWeightedHomogeneous_X ℂ weights i

noncomputable abbrev weightedProjective {n : ℕ} (weights : Fin (n + 1) → ℕ) : Scheme :=
  Proj (weightedGrading weights)

noncomputable abbrev coordinateOpen {n : ℕ} (weights : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (weightedProjective weights).Opens := Proj.basicOpen (weightedGrading weights) (coordinate i)

/-- Fractions with denominator a power of `xᵢ` and numerator a weighted monomial, with each
exponent at most the positive weight of `xᵢ`. -/
noncomputable def monomialFractions {n : ℕ} (weights : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    Set (Away (weightedGrading weights) (coordinate i)) :=
  { Away.mk (weightedGrading weights) (coordinate_degree weights i) denominator
      (∏ j, coordinate j ^ exponents j)
      (degree ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ coordinate_degree weights j) |
        (denominator : ℕ) (exponents : Fin (n + 1) → ℕ)
        (degree : ∑ j, exponents j • weights j = denominator • weights i)
        (_ : ∀ j, exponents j ≤ weights i) }

noncomputable def chartConstant {n : ℕ} (weights : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (c : ℂ) :
    Away (weightedGrading weights) (coordinate i) :=
  algebraMap (weightedGrading weights 0) _
    ⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C weights c⟩

/-- The canonical pullback from the actual degree-zero localization to sections on the
inverse-image open. -/
noncomputable def chartPullback {n : ℕ} (weights : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (positive : 0 < weights i) {Z : Scheme} (ψ : Z ⟶ weightedProjective weights) :=
  ((Proj.basicOpenIsoAway (weightedGrading weights) (coordinate i)
      (coordinate_degree weights i) positive).hom ≫
    (coordinateOpen weights i).topIso.inv ≫ (ψ ∣_ coordinateOpen weights i).appTop).hom

theorem main :
  ∀ (n : ℕ) (weights : Fin (n + 1) → ℕ) (positive : ∀ i, 0 < weights i)
    (Z : Scheme) (ψ : Z ⟶ weightedProjective weights),
    IsClosedImmersion ψ ↔ ∀ i,
      IsAffine ((ψ ⁻¹ᵁ coordinateOpen weights i).toScheme) ∧
        Subring.closure (chartPullback weights i (positive i) ψ ''
          (Set.range (chartConstant weights i) ∪ monomialFractions weights i)) = ⊤ := by
  sorry

end OMA.S_mo_444176
