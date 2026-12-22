import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The degree-15 conjecture for surfaces in projective four-space

Source: https://mathoverflow.net/questions/300116/a-question-on-surfaces-in-mathbbp4
Conjecture 3: https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/273/250/1035
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

A compact complex surface holomorphically embedded in projective space is a
smooth projective surface by Chow's theorem. Its degree is the cardinality
of a transverse complementary linear section. General type is expressed by
quadratic growth of the plurigenera along arbitrarily large tensor powers.
-/

namespace OMA.S_mo_300116

open Function Manifold Set
open scoped ContDiff Manifold LinearAlgebra.Projectivization

universe u

noncomputable section

abbrev SurfaceCoords := Fin 2 → ℂ
abbrev HomogeneousCoords := Fin 5 → ℂ
abbrev ComplexModel := modelWithCornersSelf ℂ SurfaceCoords

variable {X : Type u} [TopologicalSpace X] [ChartedSpace SurfaceCoords X]

/-- A nonvanishing holomorphic lift to homogeneous coordinates near the given point. -/
structure LocalLift (e : X → ℙ ℂ HomogeneousCoords) (x : X) where
  domain : Set SurfaceCoords
  isOpen : IsOpen domain
  mem_domain : chartAt SurfaceCoords x x ∈ domain
  subset_target : domain ⊆ (chartAt SurfaceCoords x).target
  lift : SurfaceCoords → HomogeneousCoords
  holomorphic : AnalyticOnNhd ℂ lift domain
  represents : ∀ z ∈ domain, ∃ hz : lift z ≠ 0,
    Projectivization.mk ℂ (lift z) hz = e ((chartAt SurfaceCoords x).symm z)

/-- The derivative of a projective map is computed modulo its value line. -/
def IsHolomorphicEmbedding (e : X → ℙ ℂ HomogeneousCoords) : Prop :=
  Injective e ∧ ∀ x : X, ∃ l : LocalLift e x, ∀ v : SurfaceCoords,
    fderiv ℂ l.lift (chartAt SurfaceCoords x x) v ∈ (e x).submodule → v = 0

/-- A transverse complementary projective plane is the projectivization of
the kernel of a surjection to complex two-space. -/
def HasDegree (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ) : Prop :=
  ∃ A : HomogeneousCoords →L[ℂ] SurfaceCoords,
    Surjective A ∧
    let sectionPoints : Set X := {x | (e x).submodule ≤ A.toLinearMap.ker}
    sectionPoints.Finite ∧ sectionPoints.ncard = d ∧
    ∀ x ∈ sectionPoints, ∃ l : LocalLift e x,
      Surjective (fderiv ℂ (fun z => A (l.lift z)) (chartAt SurfaceCoords x x))

/-- The local coefficients of a global section of the (m)-th tensor power
of the canonical bundle, extended by zero outside the chart targets. -/
def IsPluricanonical (m : ℕ) (s : X → SurfaceCoords → ℂ) : Prop :=
  (∀ x : X, AnalyticOnNhd ℂ (s x) (chartAt SurfaceCoords x).target) ∧
  (∀ x : X, ∀ z ∉ (chartAt SurfaceCoords x).target, s x z = 0) ∧
  ∀ (x y : X) (z : SurfaceCoords),
    z ∈ (chartAt SurfaceCoords x).target →
    (chartAt SurfaceCoords x).symm z ∈ (chartAt SurfaceCoords y).source →
    let changeCoords := fun w : SurfaceCoords =>
      chartAt SurfaceCoords y ((chartAt SurfaceCoords x).symm w)
    s x z = s y (changeCoords z) *
      LinearMap.det (fderiv ℂ changeCoords z).toLinearMap ^ m

def IsOfGeneralType (X : Type u) [TopologicalSpace X] [ChartedSpace SurfaceCoords X] :
    Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ m k : ℕ, N ≤ m ∧ c * (m : ℝ) ^ 2 ≤ (k : ℝ) ∧
    ∃ s : Fin k → X → SurfaceCoords → ℂ,
      LinearIndependent ℂ s ∧ ∀ i, IsPluricanonical m (s i)

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace SurfaceCoords X]
      [IsManifold ComplexModel ω X] (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ),
      IsHolomorphicEmbedding e → HasDegree e d → 15 < d → IsOfGeneralType X := by
  sorry

end

end OMA.S_mo_300116
