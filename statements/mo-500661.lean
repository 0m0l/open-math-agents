import Mathlib
/-!
# Weak convergence of measures in Hilbert space and convergence of norms
Source: https://mathoverflow.net/questions/500661
Credit: @Aryan-Poonacha
Does it follow that the images of the measures under the norm converge weakly on $\mathbb{R}$?
The question had no accepted answer on 2026-11-29. The answer and proof here are
this submission's own. The additional questions on uniform integrability, convergence
in the norm topology, and strengthened hypotheses are left out.

Net = directed preorder with atTop. Weak convergence is tested against bounded functions continuous for
the weak topology (WeakSpace). Integrability of the norm is assumed, as stated in hypothesis (2).
-/
namespace OMA.S_mo_500661

open MeasureTheory

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℝ H)
    [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (μs : ι → Measure H) [∀ a, IsProbabilityMeasure (μs a)]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (h1 : ∀ f : BoundedContinuousFunction (WeakSpace ℝ H) ℝ,
      Filter.Tendsto (fun a => ∫ x, f (toWeakSpace ℝ H x) ∂(μs a)) Filter.atTop
        (nhds (∫ x, f (toWeakSpace ℝ H x) ∂μ)))
    (hint : ∀ a, Integrable (fun x => ‖x‖) (μs a))
    (hintμ : Integrable (fun x => ‖x‖) μ)
    (h2 : Filter.Tendsto (fun a => ∫ x, ‖x‖ ∂(μs a)) Filter.atTop (nhds (∫ x, ‖x‖ ∂μ))),
    ∀ g : BoundedContinuousFunction ℝ ℝ,
      Filter.Tendsto (fun a => ∫ x, g ‖x‖ ∂(μs a)) Filter.atTop (nhds (∫ x, g ‖x‖ ∂μ)) := by
  sorry

end OMA.S_mo_500661

