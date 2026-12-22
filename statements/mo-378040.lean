import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Differential of a measure-valued smoothing map

Source: https://mathoverflow.net/questions/378040
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The ambient space of finite signed measures carries the total variation
norm. Bounded continuous test functions realize it as a closed linear
subspace of a Banach dual. In a chart the derivative is the ordinary
Fréchet derivative, and its directional values are signed measures.
-/

namespace OMA.S_mo_378040

open MeasureTheory

noncomputable section

abbrev Tests (X : Type) [TopologicalSpace X] := BoundedContinuousFunction X ℝ
abbrev TestDual (X : Type) [TopologicalSpace X] := Tests X →L[ℝ] ℝ

def signedIntegral {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (s : SignedMeasure X) (φ : Tests X) : ℝ :=
  (∫ x, φ x ∂s.toJordanDecomposition.posPart) - ∫ x, φ x ∂s.toJordanDecomposition.negPart

theorem main :
    ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X],
      ∃ J : SignedMeasure X →ₗ[ℝ] TestDual X,
        IsClosed (Set.range J) ∧
        (∀ s : SignedMeasure X, ‖J s‖ = (s.totalVariation Set.univ).toReal) ∧
        (∀ s : SignedMeasure X, ∀ φ : Tests X, J s φ = signedIntegral s φ) ∧
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
          (S : E → SignedMeasure X) (y : E) (D : E →L[ℝ] TestDual X),
          HasFDerivAt (fun z => J (S z)) D y →
          (∀ v : E, ∃ s : SignedMeasure X, J s = D v ∧
            ∀ φ : Tests X, HasDerivAt (fun t : ℝ => J (S (y + t • v)) φ)
              (signedIntegral s φ) 0) ∧
          IsLeast {C : ℝ | 0 ≤ C ∧ ∀ v : E, ‖D v‖ ≤ C * ‖v‖}
            (sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ r = ‖D v‖}) := by
  sorry

end

end OMA.S_mo_378040
