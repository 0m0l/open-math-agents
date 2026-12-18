import Mathlib

/-!
# Convexity and probability

Source: https://mathoverflow.net/questions/100261
Credit: @marcusbuffett

One sampling model chooses a uniform center in the unit-volume convex
body and takes the homothetic copy of the body about that center with
volume v. The probability of containing p is the volume of the
intersection of the original body with its reflected, scaled translate
consisting of the centers whose copies contain p.
-/

open Set MeasureTheory
open scoped Pointwise

namespace OMA.S_mo_100261

def sample {E : Type*} [AddCommGroup E] [Module ℝ E] (B : Set E) (t : ℝ) (c : E) :
    Set E := ((1 - t) • c) +ᵥ (t • B)

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (B : Set E) (v : ℝ),
    IsCompact B → Convex ℝ B → μ B = 1 → 0 < v → v < 1 →
    let t := v ^ (1 / (Module.finrank ℝ E : ℝ))
    IsProbabilityMeasure (μ.restrict B) ∧
    (∀ c ∈ B, IsCompact (sample B t c) ∧ Convex ℝ (sample B t c) ∧
      sample B t c ⊆ B ∧ μ (sample B t c) = ENNReal.ofReal v) ∧
    (∀ p ∈ B, (μ.restrict B) {c | p ∈ sample B t c} =
      μ (B ∩ (fun x ↦ (1 - t)⁻¹ • (p - t • x)) '' B)) := by
  sorry

end OMA.S_mo_100261
