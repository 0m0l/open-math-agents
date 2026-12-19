import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.Ring

/-!
# The time-integral law from finite-dimensional distributions

Source: https://mathoverflow.net/questions/112102

For a bounded jointly measurable real process, the nth moment of the time
integral is the integral over n time coordinates of the joint product
moment of the process. Summing these moments with coefficients z^n/n!
gives its complex moment-generating function for every complex z.
This determines the law without requiring continuous paths. When the
paths are integrable almost everywhere, truncating the process gives a
sequence of such formulas whose characteristic functions converge to
the characteristic function of the original time integral.

In the Markov setting in the question, for ordered observation times the
joint law in the formula is obtained by multiplying successive transition
densities starting at the given initial value. Permuting the observation
times does not affect the product moment. For ordinary time integration
take the time measure to be Lebesgue measure restricted to the given
interval. The result reconstructs a probability law; a density for it
requires absolute continuity of that law.

For the Markov transition-density factorization, see Arthur J. Krener,
*Reciprocal diffusions in flat space*, equation (1.1)
(https://www.math.ucdavis.edu/~krener/51-75/72.PTRF97.pdf).
-/

namespace OMA.S_mo_112102

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

noncomputable def timeIntegral {Ω T : Type*} [MeasurableSpace T]
    (ν : Measure T) (X : Ω × T → ℝ) (ω : Ω) : ℝ :=
  ∫ t, X (ω, t) ∂ν

noncomputable def snapshots {Ω T : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω × T → ℝ) {n : ℕ} (t : Fin n → T) : Measure (Fin n → ℝ) :=
  μ.map (fun ω i => X (ω, t i))

noncomputable def coefficient {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T) (X : Ω × T → ℝ) (n : ℕ) : ℝ :=
  ∫ t : Fin n → T, (∫ y : Fin n → ℝ, ∏ i, y i ∂(snapshots μ X t))
     ∂(Measure.pi (fun _ : Fin n => ν))

noncomputable def truncate (m : ℕ) (x : ℝ) : ℝ :=
  min (max x (-(m : ℝ))) (m : ℝ)

theorem main :
    (∀ {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
      (μ : Measure Ω) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (X : Ω × T → ℝ) (B : ℝ),
      Measurable X → (∀ a, ‖X a‖ ≤ B) →
      (∀ n : ℕ, (∫ ω, (timeIntegral ν X ω)^n ∂μ) = coefficient μ ν X n) ∧
      (∀ z : ℂ, HasSum (fun n : ℕ => (z^n / (n.factorial : ℂ)) * (coefficient μ ν X n : ℂ))
        (complexMGF (timeIntegral ν X) μ z))) ∧
    (∀ {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
      (μ : Measure Ω) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (X : Ω × T → ℝ), Measurable X → (∀ᵐ ω ∂μ, Integrable (fun t => X (ω,t)) ν) →
      ∀ u : ℝ, Tendsto
        (fun m : ℕ => complexMGF (timeIntegral ν (fun x => truncate m (X x))) μ (u * Complex.I))
        atTop (𝓝 (complexMGF (timeIntegral ν X) μ (u * Complex.I)))) ∧
    (∀ {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T]
      (μ : Measure Ω) (μ' : Measure Ω') (ν : Measure T)
      [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
      (X : Ω × T → ℝ) (Y : Ω' × T → ℝ),
      Measurable X → Measurable Y →
      (∀ᵐ ω ∂μ, Integrable (fun t => X (ω,t)) ν) →
      (∀ᵐ ω ∂μ', Integrable (fun t => Y (ω,t)) ν) →
      (∀ (n : ℕ) (t : Fin n → T), snapshots μ X t = snapshots μ' Y t) →
      μ.map (timeIntegral ν X) = μ'.map (timeIntegral ν Y)) := by
  sorry

end OMA.S_mo_112102
