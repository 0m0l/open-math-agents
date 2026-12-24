import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Restricting radial Sobolev rearrangement to a subset

Source: https://mathoverflow.net/questions/419957

We use the source's explicit definitions of the input space and the radial
output space. Equalities of Sobolev functions are understood almost everywhere.
The nonnegative integrals take values in the extended nonnegative reals, so
moment preservation also makes sense when a moment is infinite.
-/

namespace OMA.S_mo_419957

open MeasureTheory
open scoped ENNReal ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The distributional differential, tested in every constant direction.
Its operator norm equals the Euclidean norm of the weak gradient. -/
def HasWeakDerivative {n : ℕ} (u : E n → ℝ) (G : E n → E n →L[ℝ] ℝ) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : E n,
    (∫ x, u x * fderiv ℝ φ x v) = -(∫ x, G x v * φ x)

/-- The `p`-moment of the norm on a measurable subset. -/
noncomputable def moment {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ‖u x‖ₑ ^ p

/-- The Dirichlet energy restricted to a measurable subset. -/
noncomputable def energy {n : ℕ} (Ω : Set (E n)) (G : E n → E n →L[ℝ] ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ‖G x‖ₑ ^ (2 : ℕ)

/-- Given a measurable subset and a nonnegative function in the source's
`D^{1,2}` (function in `L⁶`, weak gradient in `L²`), does there always exist
a nonnegative radial `H¹` function with no larger Dirichlet energy and with
all moments of order greater than one preserved on this subset? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ Ω : Set (E n), MeasurableSet Ω →
      ∀ (u : E n → ℝ) (G : E n → E n →L[ℝ] ℝ),
        MemLp u 6 volume → MemLp G 2 volume → HasWeakDerivative u G →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        ∃ (v : E n → ℝ) (H : E n → E n →L[ℝ] ℝ),
          MemLp v 2 volume ∧ MemLp H 2 volume ∧ HasWeakDerivative v H ∧
          (∀ᵐ x ∂volume, 0 ≤ v x) ∧
          (∃ f : ℝ → ℝ, v =ᵐ[volume] fun x => f ‖x‖) ∧
          energy Ω H ≤ energy Ω G ∧ ∀ p : ℝ, 1 < p → moment Ω v p = moment Ω u p := by
  sorry

end OMA.S_mo_419957
