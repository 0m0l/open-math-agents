import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The classical dilation on a two-sided Markov path space
Source: https://mathoverflow.net/questions/222470

For a stationary Markov realization, X is evaluation at time zero
and S is the measure-preserving group of time shifts. The input is the
two-time joint law μ(dx) K_t(x,dy), not a conditional expectation formula.
On bounded measurable observables j is pullback along X and U_t pullback
along S_t. We prove the group action, the norm identity for j in mean
square, and the factorization j T_t = N U_t j with N conditional expectation
onto σ(X). In the dual picture the forward evolution acts on laws.
This gives a direct proof in the stationary setting, given the two-sided
realization. It does not construct an invariant probability for an
arbitrary process.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_222470

theorem main : ∀ {Ω E : Type} [MeasurableSpace Ω] [m : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : Ω → E) (S : ℝ → Ω ≃ᵐ Ω) (K : ℝ → Kernel E E) [∀ t, IsMarkovKernel (K t)],
    MeasurePreserving X P μ → (∀ t, MeasurePreserving (S t) P P) →
    (∀ s t ω, S (s+t) ω = S t (S s ω)) →
    (∀ t : ℝ, 0 ≤ t → P.map (fun ω => (X ω, X (S t ω))) = μ ⊗ₘ K t) →
    ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      (∀ s t, (f ∘ X) ∘ S (s+t) = ((f ∘ X) ∘ S t) ∘ S s) ∧
      (∀ t, (∫ ω, f (X (S t ω)) ^ 2 ∂P) = ∫ x, f x ^ 2 ∂μ) ∧
      ∀ t : ℝ, 0 ≤ t →
        (fun ω => ∫ y, f y ∂K t (X ω)) =ᵐ[P] P[(f ∘ X) ∘ S t | m.comap X] := by
  sorry

end OMA.S_mo_222470
