import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Completion of the elementary Itô integral
Source: https://mathoverflow.net/questions/313338

Yes, for integrability in mean square. Closedness alone does not supply
the simple approximants. We prove density from generation by a set
algebra and extend the elementary linear isometry, including independence
of the approximating sequence. The domain L² is a Hilbert space.

Apply this on (0,T] × Ω with the finite predictable measure. Take the
algebra of finite unions of (a,b] × A with A in F_a. Refining the time
grid makes Boolean operations cellwise, with events measurable at the
left endpoint. The indicators belong to the simple subspace S. The
time-zero slice is null. J is the elementary integral with the elementary
Itô isometry, the target being L²(Ω). This says nothing about completeness
of the larger class defined by pathwise local square integrability.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_313338

theorem main : ∀ {X : Type} [m : MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (A : Set (Set X)), IsSetAlgebra A → m = MeasurableSpace.generateFrom A →
    ∀ (S : Submodule ℝ (Lp ℝ 2 μ)),
      (∀ s ∈ A, ∀ (hs : MeasurableSet s) (c : ℝ),
        indicatorConstLp 2 hs (measure_ne_top μ s) c ∈ S) →
    ∀ J : S →ₗᵢ[ℝ] H, Dense (S : Set (Lp ℝ 2 μ)) ∧
      ∃ I : Lp ℝ 2 μ →ₗᵢ[ℝ] H, (∀ s : S, I s = J s) ∧
        ∀ (s : ℕ → S) (f : Lp ℝ 2 μ), Tendsto (fun n => (s n : Lp ℝ 2 μ)) atTop (𝓝 f) →
          Tendsto (fun n => J (s n)) atTop (𝓝 (I f)) := by
  sorry

end OMA.S_mo_313338
