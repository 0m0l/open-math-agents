import Mathlib

/-!
# The Lebesgue decomposition of a measure

Source: https://mathoverflow.net/questions/397315
Credit: @vince-gonzalez

The post asks for a reference for the well-known result that any non-negative Radon measure
decomposes into a part that is absolutely continuous, given by an $L^1$ density, and a singular
part.

Formalized here is that decomposition in the form Mathlib provides it: for measures $\mu$ and $\nu$
admitting a Lebesgue decomposition, $\mu$ is the sum of its singular part with respect to $\nu$ and
the measure with density the Radon-Nikodym derivative of $\mu$ with respect to $\nu$. Taking $\nu$
to be Lebesgue measure is the statement the post is asking about.

NOT captured: the Radon hypothesis and local compactness of the underlying space, the identification
of the absolutely continuous part with an $L^1$ function rather than a density, and the uniqueness
of the decomposition.
-/

namespace OMA.S_mo_397315

theorem main : ∀ (α : Type) [MeasurableSpace α] (mu nu : MeasureTheory.Measure α)
    [mu.HaveLebesgueDecomposition nu],
    mu.singularPart nu + nu.withDensity (mu.rnDeriv nu) = mu := by
  sorry

end OMA.S_mo_397315
