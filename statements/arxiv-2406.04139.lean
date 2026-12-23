import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Weakly semiample cotangent bundles and infinite fundamental group

Francesco Esposito and Ernesto C. Mistretta, https://arxiv.org/abs/2406.04139,
Definition 2.4 and Conjecture 5.7. The abstract, Remark 5.9 and Theorem
5.13(ii) specify the case of Kodaira dimension strictly below the dimension
of the manifold. The displayed inequality in Conjecture 5.7 is reversed.

We use chart transition laws for symmetric differentials and for sections
of tensor powers of the canonical bundle.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2406_04139

open scoped Manifold ContDiff
open Set

universe u

abbrev Coordinates (n : ℕ) := Fin n → ℂ
noncomputable abbrev ComplexModel (n : ℕ) := 𝓘(ℂ, Coordinates n)

noncomputable section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]

/-- The derivative of the transition from chart a to chart b at x in
their overlap. The charts' partial maps are used only on this overlap. -/
def transitionDerivative (a b x : X) : Coordinates n →L[ℂ] Coordinates n :=
  fderiv ℂ (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
    (chartAt (Coordinates n) a x)

/-- Chart coefficients and the overlap law for a holomorphic section
of Symᵐ of the cotangent bundle. -/
def IsSymmetricDifferential (m : ℕ)
    (P : X → Coordinates n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, (P a z).IsHomogeneous m) ∧
  (∀ (a : X) (d : Fin n →₀ ℕ),
    DifferentiableOn ℂ (fun z => (P a z).coeff d) (chartAt (Coordinates n) a).target) ∧
  ∀ (a b x : X), x ∈ (chartAt (Coordinates n) a).source →
    x ∈ (chartAt (Coordinates n) b).source → ∀ v : Coordinates n,
    MvPolynomial.eval v (P a (chartAt (Coordinates n) a x)) =
      MvPolynomial.eval (transitionDerivative a b x v) (P b (chartAt (Coordinates n) b x))

/-- Base-point freeness of O(m) on the projectivized cotangent bundle.
A nonzero tangent vector represents a one-dimensional quotient of
the cotangent fiber. -/
def HasWeaklySemiampleCotangent (X : Type u) (n : ℕ) [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ (a : X) (z : Coordinates n),
    z ∈ (chartAt (Coordinates n) a).target → ∀ v : Coordinates n, v ≠ 0 →
      ∃ P : X → Coordinates n → MvPolynomial (Fin n) ℂ,
        IsSymmetricDifferential m P ∧ MvPolynomial.eval v (P a z) ≠ 0

/-- The chart coefficients of a section of the m-th tensor power
of the canonical bundle. -/
def IsPluricanonical (m : ℕ) (F : X → Coordinates n → ℂ) : Prop :=
  (∀ a, DifferentiableOn ℂ (F a) (chartAt (Coordinates n) a).target) ∧
  ∀ (a b x : X), x ∈ (chartAt (Coordinates n) a).source →
    x ∈ (chartAt (Coordinates n) b).source →
    F a (chartAt (Coordinates n) a x) =
      F b (chartAt (Coordinates n) b x) *
        (LinearMap.det (transitionDerivative (n := n) a b x).toLinearMap) ^ m

/-- Maximal Kodaira dimension, expressed by a pluricanonical map
having full differential rank somewhere. The ratios are evaluated
where the denominator section is nonzero. -/
def IsOfGeneralType (X : Type u) (n : ℕ) [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] : Prop :=
  ∃ (m : ℕ) (F₀ : X → Coordinates n → ℂ) (F : Fin n → X → Coordinates n → ℂ),
    0 < m ∧ IsPluricanonical m F₀ ∧ (∀ i, IsPluricanonical m (F i)) ∧
      ∃ (a : X) (z : Coordinates n),
        z ∈ (chartAt (Coordinates n) a).target ∧ F₀ a z ≠ 0 ∧
        Function.Surjective (fderiv ℂ (fun w i => F i a w / F₀ a w) z)

/-- Conjecture 5.7 for a connected compact complex manifold. -/
theorem main :
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
    ¬ IsOfGeneralType X n → HasWeaklySemiampleCotangent X n →
      ∀ x : X, Infinite (FundamentalGroup X x) := by
  sorry

end

end OMA.S_arxiv_2406_04139
