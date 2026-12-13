import Mathlib

/-!
# Stability of convergence in distribution under randomization
Source: https://mathoverflow.net/questions/178664

The asker has non-negative continuous processes `X^n` whose total mass lives on `[m, M]`, where
`M = sup_{0 ≤ s ≤ T} B_s` and `m = inf_{0 ≤ s ≤ T} B_s` for a continuous process `B` (a Brownian
motion in the question; here any process with continuous paths, which is more general), and a
limit process `Y` with the same support property.  He asks whether convergence in distribution of
`∫_{-x}^{x} X^n_t dt` to `∫_{-x}^{x} Y_t dt` for every `x > 0` forces convergence in distribution
of the full integrals `∫_ℝ X^n_t dt → ∫_ℝ Y_t dt`.  The claim below says yes (no extra assumption
is needed).  Convergence in distribution is stated as convergence of `E f(.)` for every bounded
continuous `f`.  The support hypothesis "integral over ℝ equals integral over `[m, M]`" is
expressed for continuous non-negative processes as vanishing outside `[m, M]`.
The idea is tightness: `[m, M]` is a.s. bounded, so the truncated and full integrals agree
outside an event of small probability, uniformly in `n`.
-/

namespace OMA.S_mo_178664

open MeasureTheory Filter Topology

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ), 0 < T →
    ∀ (B : ℝ → Ω → ℝ), (∀ ω, Continuous fun t => B t ω) → (∀ t, Measurable (B t)) →
    ∀ (X : ℕ → ℝ → Ω → ℝ) (Y : ℝ → Ω → ℝ),
    (∀ n, Measurable (fun p : ℝ × Ω => X n p.1 p.2)) →
    (∀ n ω, Continuous fun t => X n t ω) →
    (∀ n t ω, 0 ≤ X n t ω) →
    (∀ n ω t, t ∉ Set.Icc (sInf ((fun s => B s ω) '' Set.Icc 0 T))
        (sSup ((fun s => B s ω) '' Set.Icc 0 T)) → X n t ω = 0) →
    Measurable (fun p : ℝ × Ω => Y p.1 p.2) →
    (∀ ω, Continuous fun t => Y t ω) →
    (∀ ω t, t ∉ Set.Icc (sInf ((fun s => B s ω) '' Set.Icc 0 T))
        (sSup ((fun s => B s ω) '' Set.Icc 0 T)) → Y t ω = 0) →
    (∀ x : ℝ, 0 < x → ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ ω, f (∫ t in Set.Icc (-x) x, X n t ω) ∂P) atTop
        (𝓝 (∫ ω, f (∫ t in Set.Icc (-x) x, Y t ω) ∂P))) →
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ ω, f (∫ t, X n t ω) ∂P) atTop
        (𝓝 (∫ ω, f (∫ t, Y t ω) ∂P)) := by
  sorry

end OMA.S_mo_178664
