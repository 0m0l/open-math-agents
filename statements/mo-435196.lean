import Mathlib

/-!
# Maximizing the first Neumann nodal length

The question asks for the supremum of the first positive Neumann nodal length
among planar convex domains of diameter two, and whether a domain attains it.
This statement formulates attainment by a domain and a first positive
Neumann eigenfunction, using the weak Neumann equation.

Source: https://mathoverflow.net/questions/435196
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_435196

open MeasureTheory Set
open scoped ContDiff ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The weak gradient identity in the interior of the domain. -/
def weakGradient (Ω : Set Plane) (u : Plane → ℝ) (g : Plane → Plane) : Prop :=
  ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → IsCompact (tsupport φ) →
    tsupport φ ⊆ Ω → ∀ e : Plane,
      (∫ x in Ω, u x * (fderiv ℝ φ x) e) = -(∫ x in Ω, φ x * inner ℝ (g x) e)

/-- Smooth test functions on the whole plane impose the natural Neumann boundary condition. -/
def isNeumannEigenfunction (Ω : Set Plane) (lam : ℝ) (u : Plane → ℝ) : Prop :=
  ContinuousOn u Ω ∧ MemLp u 2 (volume.restrict Ω) ∧ (∫ x in Ω, u x ^ 2) = 1 ∧
    ∃ g : Plane → Plane, MemLp g 2 (volume.restrict Ω) ∧ weakGradient Ω u g ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ →
        (∫ x in Ω, inner ℝ (g x) (gradient φ x)) = lam * (∫ x in Ω, u x * φ x)

def isFirstNeumannEigenfunction (Ω : Set Plane) (u : Plane → ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ isNeumannEigenfunction Ω lam u ∧
    ∀ (other : ℝ) (v : Plane → ℝ), 0 < other →
      isNeumannEigenfunction Ω other v → lam ≤ other

def admissible (Ω : Set Plane) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Metric.diam Ω = 2

noncomputable def nodalLength (Ω : Set Plane) (u : Plane → ℝ) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (Ω ∩ {x | u x = 0})

theorem main :
    ∃ (Ω : Set Plane) (u : Plane → ℝ),
      admissible Ω ∧ isFirstNeumannEigenfunction Ω u ∧ nodalLength Ω u < ⊤ ∧
      ∀ (D : Set Plane) (v : Plane → ℝ), admissible D →
        isFirstNeumannEigenfunction D v → nodalLength D v ≤ nodalLength Ω u := by
  sorry

end OMA.S_mo_435196
