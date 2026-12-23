import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Reduced special fibers for rationally connected varieties

Source: https://mathoverflow.net/questions/427324/degenerations-of-rationally-connected-varieties
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Rational connectedness uses the condition that a morphism from the
projective line joins each pair of points over the algebraic closure.
See Colliot-Thélène and Skorobogatov, Definition 13.1.1.
-/

namespace OMA.S_mo_427324

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev R := PowerSeries ℂ
abbrev K := LaurentSeries ℂ
abbrev GeometricField := AlgebraicClosure K

abbrev Base := Spec (CommRingCat.of R)
abbrev GenericPoint := Spec (CommRingCat.of K)
abbrev SpecialPoint := Spec (CommRingCat.of ℂ)
abbrev GeometricPoint := Spec (CommRingCat.of GeometricField)

def genericInclusion : GenericPoint ⟶ Base :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

def specialInclusion : SpecialPoint ⟶ Base :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := ℂ)))

def geometricProjection : GeometricPoint ⟶ GenericPoint :=
  Spec.map (CommRingCat.ofHom (algebraMap K GeometricField))

local instance gradedPolynomialRing (k : CommRingCat) (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

abbrev projectiveSpace (k : CommRingCat) (n : ℕ) : Scheme :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

def projectiveProjection (k : CommRingCat) (n : ℕ) : projectiveSpace k n ⟶ Spec k :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

def IsProjective {X : Scheme} (f : X ⟶ GenericPoint) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ projectiveSpace (CommRingCat.of K) n),
    IsClosedImmersion j ∧ j ≫ projectiveProjection (CommRingCat.of K) n = f

abbrev ProjectiveLine := projectiveSpace (CommRingCat.of GeometricField) 1

abbrev lineProjection : ProjectiveLine ⟶ GeometricPoint :=
  projectiveProjection (CommRingCat.of GeometricField) 1

/-- A map to X over the generic point from the projective line over the
algebraic closure corresponds to a map to the geometric base change. -/
def IsRationallyConnected {X : Scheme} (f : X ⟶ GenericPoint) : Prop :=
  ∀ (a b : GeometricPoint ⟶ X),
    a ≫ f = geometricProjection → b ≫ f = geometricProjection →
    ∃ (c : ProjectiveLine ⟶ X) (s t : GeometricPoint ⟶ ProjectiveLine),
      c ≫ f = lineProjection ≫ geometricProjection ∧
      s ≫ lineProjection = 𝟙 GeometricPoint ∧ t ≫ lineProjection = 𝟙 GeometricPoint ∧
      s ≫ c = a ∧ t ≫ c = b

theorem main :
    ∀ (X : Scheme) (f : X ⟶ GenericPoint),
      Smooth f → GeometricallyIntegral f → IsProjective f → IsRationallyConnected f →
      ∃ (model : Scheme) (π : model ⟶ Base),
        IsProper π ∧ (∀ x : model, IsRegularLocalRing (model.presheaf.stalk x)) ∧
        IsReduced (pullback π specialInclusion) ∧
        ∃ e : pullback π genericInclusion ≅ X, e.hom ≫ f = pullback.snd π genericInclusion := by
  sorry

end

end OMA.S_mo_427324
