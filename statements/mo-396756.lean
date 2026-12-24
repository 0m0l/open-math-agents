import Mathlib

/-!
# Nonvanishing at the source of a Dirichlet problem

Source: https://mathoverflow.net/questions/396756

The question asks whether nonvanishing for almost every small parameter holds
at any interior source point, as suggested by the example on a ball. We take
that interpretation and translate the source point to the origin. The solution
is continuous up to the boundary, with the equation interpreted distributionally
because the forcing is singular at the origin.
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace OMA.S_mo_396756

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- At each boundary point the domain is locally the negative set of a smooth
function with nonzero derivative. -/
def HasSmoothBoundary (Ω : Set Point) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set Point) (ρ : Point → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧
      fderiv ℝ ρ x ≠ 0 ∧ U ∩ Ω = U ∩ {y | ρ y < 0}

/-- The continuous zero extension enforces the Dirichlet boundary condition. -/
def WeakDirichlet (Ω : Set Point) (t : ℝ) (f u : Point → ℝ) : Prop :=
  Continuous u ∧ Set.EqOn u 0 Ωᶜ ∧
    ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, u x * (Laplacian.laplacian φ x + t * φ x)) = ∫ x in Ω, f x * φ x

def IsDirichletEigenvalue (Ω : Set Point) (t : ℝ) : Prop :=
  ∃ u : Point → ℝ, u ≠ 0 ∧ WeakDirichlet Ω t 0 u

theorem main :
    ∀ Ω : Set Point, IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      HasSmoothBoundary Ω → (0 : Point) ∈ Ω →
      ∀ lower lam upper : ℝ, lower < lam → lam < upper →
        IsDirichletEigenvalue Ω lower → IsDirichletEigenvalue Ω upper →
        (∀ t ∈ Set.Ioo lower upper, ¬ IsDirichletEigenvalue Ω t) →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ lam - lower ∧
          ∀ᵐ ε ∂volume.restrict (Set.Ico 0 ε₁),
            ∃ u : Point → ℝ, WeakDirichlet Ω (lam - ε) (fun x => ‖x‖⁻¹) u ∧
              u 0 ≠ 0 ∧ ∀ v : Point → ℝ,
                WeakDirichlet Ω (lam - ε) (fun x => ‖x‖⁻¹) v → v = u := by
  sorry

end OMA.S_mo_396756
