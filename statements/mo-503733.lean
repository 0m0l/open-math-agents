import Mathlib

/-!
# Smooth gradient approximation for finite Fisher information

On a smooth bounded Euclidean domain, the logarithmic derivative of a probability
density with finite Fisher information should lie in the weighted L² closure of
gradients of functions that are C¹ on the closure of the domain. The distributional
identity ∇ρ = ρv specifies the logarithmic derivative even where the density vanishes.

Source: https://mathoverflow.net/questions/503733
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_503733

open MeasureTheory Set Filter
open scoped ContDiff Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A smooth defining function with nonzero derivative on the boundary. -/
def smoothDomain {d : ℕ} (Ω : Set (Space d)) : Prop :=
  ∃ r : Space d → ℝ,
    ContDiff ℝ ∞ r ∧ Ω = {x | r x < 0} ∧
      ∀ x ∈ frontier Ω, fderiv ℝ r x ≠ 0

noncomputable def densityMeasure {d : ℕ} (Ω : Set (Space d))
    (ρ : Space d → ℝ) : Measure (Space d) :=
  (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- The weak density gradient has Lebesgue density ρv on Ω. -/
def hasLogDerivative {d : ℕ} (Ω : Set (Space d))
    (ρ : Space d → ℝ) (v : Space d → Space d) : Prop :=
  IntegrableOn (fun x => ρ x • v x) Ω ∧
    ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → IsCompact (tsupport φ) →
      tsupport φ ⊆ Ω → ∀ e : Space d,
        (∫ x in Ω, ρ x * (fderiv ℝ φ x) e) =
          -(∫ x in Ω, φ x * ρ x * inner ℝ (v x) e)

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (Space d)), Ω.Nonempty →
      Bornology.IsBounded Ω → smoothDomain Ω →
      ∀ (ρ : Space d → ℝ) (v : Space d → Space d),
        IntegrableOn ρ Ω → (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x) →
        (∫ x in Ω, ρ x) = 1 → hasLogDerivative Ω ρ v →
        MemLp v 2 (densityMeasure Ω ρ) →
        ∃ φ : ℕ → Space d → ℝ,
          (∀ n, ContDiffOn ℝ 1 (φ n) (closure Ω)) ∧
          Tendsto (fun n =>
            ∫ x, ‖v x - gradient (φ n) x‖ ^ 2 ∂(densityMeasure Ω ρ)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_503733
