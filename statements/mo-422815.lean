import Mathlib

/-!
# Maximal function to high power

Source: https://mathoverflow.net/questions/422815 (Dorian).
Credit: @MattGaiser

For every positive dimension and every positive exponent parameter, this states the requested
existence of a proper normed subspace of weak L1. The ambient space is an arbitrary finite
positive-dimensional real inner product space, equivalently Euclidean space of that dimension.
The norm is required to dominate the usual weak L1 quasi-norm, expressed by its level-set
inequalities. Functions are real-valued and identified almost everywhere on the unit ball.
Both alternative estimates in the question are included: the exponent p is either 1 or 1+a.
The real supremum convention at an unbounded supremum changes the value only on a null set:
the weak L1 bound stated in the question makes the maximal function finite almost everywhere.
Measurability of the maximal function is required to represent it as an almost-everywhere class.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.S_mo_422815

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def dom : Set E := Metric.ball 0 1
noncomputable def μ : Measure E := volume.restrict (dom : Set E)
abbrev Classes := E →ₘ[(μ : Measure E)] ℝ
noncomputable def maximal (a : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  sSup {v | ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ (dom : Set E) ∧
    v = (∫ y in Metric.ball x r, |f y|) ^ (1 + a) / r ^ (Module.finrank ℝ E)}
noncomputable def weakLevel (g : Classes (E := E)) (t : ℝ) : ℝ :=
  t * ((μ : Measure E) {x | t < |g x|}).toReal

def Weak (g : Classes (E := E)) : Prop := ∃ C : ℝ, ∀ t : ℝ, 0 < t → weakLevel g t ≤ C

def NormsSubspace (X : Submodule ℝ (Classes (E := E))) (N : X → ℝ) : Prop :=
  letI : Norm X := ⟨N⟩
  NormedSpace.Core ℝ X ∧
  (∀ x : X, Weak (x : Classes (E := E))) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (x : X) t, 0 < t → weakLevel (x : Classes (E := E)) t ≤ C * N x)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    0 < Module.finrank ℝ E → ∀ a : ℝ, 0 < a →
    ∃ (X : Submodule ℝ (Classes (E := E))) (N : X → ℝ), NormsSubspace X N ∧
      (∃ g : Classes (E := E), Weak g ∧ g ∉ X) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ p : ℝ, (p = 1 ∨ p = 1 + a) ∧ ∀ f : E → ℝ,
        Integrable f (μ : Measure E) →
        ∃ hf : AEStronglyMeasurable (maximal a f) (μ : Measure E),
          ∃ h : AEEqFun.mk (maximal a f) hf ∈ X,
            N ⟨AEEqFun.mk (maximal a f) hf, h⟩ ≤
              C * (∫ x, |f x| ∂(μ : Measure E)) ^ p := by
  sorry
end OMA.S_mo_422815
