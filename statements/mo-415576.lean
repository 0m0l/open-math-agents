import Mathlib

/-!
# Smooth fibers in Stein factorization

Source: https://mathoverflow.net/questions/415576 (Cob, 2022-02-07; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ and $Y$ be complex projective varieties with $X$ smooth, and let
$f : X \to Y$ be projective and surjective with connected fibers. Given its Stein
factorization $f = g \circ \tilde f$, the question asks, “If all scheme-theoretic fibers of $f$ are smooth and irreducible (not necessarily of the same dimension), is $g$ an isomorphism?”

Conventions: Complex projective varieties are integral projective schemes over
$\operatorname{Spec}\mathbb C$, with the complex field lifted to the universe of the schemes.
Projectivity is expressed by a closed immersion into projective space over the target,
constructed by base change from Mathlib's `Proj` of the polynomial ring in $n+1$
degree-one variables for $n : \mathbb N$. Morphisms of complex schemes commute with
the structure maps. A Stein factorization is specified by the composition equation,
finiteness of $g$, and the isomorphism from the structure sheaf of $\tilde Y$ to
the direct image along $\tilde f$, expressed on every open. Fibers use all scheme
points $y$ and Mathlib's `Scheme.Hom.fiber` over the residue field at $y$. Connectedness
and irreducibility refer to the topology of that fiber. Smoothness is relative to the
residue field for the fibers and to the complex base for $X$. The conclusion is a
scheme isomorphism.

Not stated here: The background assertion that $g$ is bijective and the comments
about a cuspidal curve, reduced fibers, and differentials.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace OMA.S_mo_415576

universe u

/-- The base scheme of complex varieties. -/
def complexBase : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

/-- The total-degree grading of the homogeneous coordinate ring of complex projective space. -/
abbrev complexProjectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℂ)

/-- The polynomial ring decomposes as the direct sum of its homogeneous pieces. -/
local instance (n : ℕ) : GradedAlgebra (complexProjectiveGrading.{u} n) :=
  MvPolynomial.gradedAlgebra

/-- The structural morphism of complex projective space of dimension `n`. -/
def complexProjectiveSpaceToBase (n : ℕ) :
    Proj (complexProjectiveGrading.{u} n) ⟶ complexBase.{u} :=
  Proj.toSpecZero (complexProjectiveGrading.{u} n) ≫
    Spec.map (CommRingCat.ofHom (R := ULift.{u} ℂ) (S := ↥(complexProjectiveGrading.{u} n 0))
      (algebraMap (ULift.{u} ℂ) ↥(complexProjectiveGrading.{u} n 0)))

/-- A projective morphism exhibited by a closed immersion into projective space over its target. -/
def IsProjectiveOverComplex {X Y : Scheme.{u}} (sY : Y ⟶ complexBase.{u}) (f : X ⟶ Y) :
    Prop :=
  ∃ (n : ℕ) (i : X ⟶ pullback (complexProjectiveSpaceToBase n) sY),
    IsClosedImmersion i ∧ i ≫ pullback.snd (complexProjectiveSpaceToBase n) sY = f

/-- The factorization through a finite map with the first map inducing a structure sheaf isomorphism
onto its direct image, checked on sections over each open of the intermediate scheme. -/
def IsSteinFactorization {X Y Z : Scheme.{u}} (f : X ⟶ Y) (h : X ⟶ Z) (g : Z ⟶ Y) :
    Prop :=
  (h ≫ g = f) ∧ IsFinite g ∧ (∀ U : Z.Opens, IsIso (h.app U))

theorem main :
    ∀ (X Y : Scheme.{u}) (sX : X ⟶ complexBase.{u}) (sY : Y ⟶ complexBase.{u}),
      (IsIntegral X → IsIntegral Y →
        IsProjectiveOverComplex (𝟙 complexBase) sX →
        IsProjectiveOverComplex (𝟙 complexBase) sY →
        Smooth sX →
        ∀ f : X ⟶ Y,
          (f ≫ sY = sX →
            IsProjectiveOverComplex sY f →
            Surjective f →
            (∀ y : Y, ConnectedSpace ↥(f.fiber y)) →
            ∀ (Z : Scheme.{u}) (h : X ⟶ Z) (g : Z ⟶ Y),
              (IsSteinFactorization f h g →
                (∀ y : Y,
                  Smooth (f.fiberToSpecResidueField y) ∧ IrreducibleSpace ↥(f.fiber y)) →
                IsIso g))) := by sorry

end OMA.S_mo_415576
