import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.DenseEmbedding

/-!
Sample-based tomography on the plane, in the more general setting of a
separable real Hilbert space. Take E to be the Euclidean plane and m to
be Lebesgue measure. A sample from the projection along a frequency t
means a sample of the scalar product with t, obtained from the usual
unit-normal Radon sample by multiplying by the length of t.

Use countably many frequencies with dense range. For each frequency take
the mean of exp(i times the observed scalar). Almost surely these means
converge simultaneously and the true density is, up to null sets, the
unique probability density matching all limits. There is no independence
condition between directions. This is asymptotic identification, with
no claim of exact inversion from finitely many noisy observations.
-/

namespace OMA.S_mo_196756

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

noncomputable def observed (x : ℕ → ℝ) (n : ℕ) : ℂ :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, wave (x j)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (m : Measure E) [SigmaFinite m] (p : E → ℝ≥0∞),
    AEMeasurable p m → ∀ [IsProbabilityMeasure (m.withDensity p)]
      (t : ℕ → E), DenseRange t →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → ℕ → Ω → ℝ),
    (∀ i j, IdentDistrib (X i j) (InnerProductSpace.toDualMap ℝ E (t i))
      P (m.withDensity p)) →
    (∀ i j k, j ≠ k → IndepFun (X i j) (X i k) P) →
    ∀ᵐ ω ∂P, ∀ q : E → ℝ≥0∞, AEMeasurable q m →
      ∀ [IsProbabilityMeasure (m.withDensity q)],
      (∀ i, Tendsto (observed (fun j => X i j ω)) atTop
        (𝓝 (charFun (m.withDensity q) (t i)))) ↔ p =ᵐ[m] q := by
  sorry

end OMA.S_mo_196756
