import Mathlib.Probability.Martingale.Centering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic

/-! If the absolute conditional mean of each observation is bounded by the
previous absolute observation, subtracting the accumulated conditional
Jensen gaps from the absolute-value process gives a supermartingale.

Source: https://mathoverflow.net/questions/298556
-/

namespace OMA.S_mo_298556

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
    StronglyAdapted ℱ X → (∀ n, Integrable (X n) μ) →
    (∀ n, |μ[X (n + 1) | ℱ n]| ≤ᵐ[μ] |X n|) →
    let A : ℕ → Ω → ℝ := fun n =>
      ∑ i ∈ Finset.range n, (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|)
    Supermartingale (fun n => (fun ω => |X n ω|) - A n) ℱ μ ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => A n ω)) ∧
    Martingale (martingalePart X ℱ μ) ℱ μ := by sorry

end OMA.S_mo_298556
