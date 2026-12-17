import Mathlib

/-!
# Area of an untilted catenoidal bridge

Nikolaos Kapouleas and Peter McGrath, *Generalizing the Linearized Doubling approach, I:
General theory and new minimal surfaces and self-shrinkers*, Lemma 2.8.
https://arxiv.org/abs/2001.04240

In the paper's cylindrical coordinates the area density is τ² cosh²(s) on both halves
of the bridge. The disk area is πr², and the radial boundary flux of the upper graph
height is its height times its radial derivative times the circumference. At the waist
the identity is understood by continuous extension.
-/

namespace OMA.S_arxiv_2001_04240

noncomputable def height (τ r : ℝ) : ℝ := τ * Real.arcosh (r / τ)

noncomputable def bridgeArea (τ r : ℝ) : ℝ :=
  4 * Real.pi * τ ^ 2 * (∫ s in 0..Real.arcosh (r / τ), Real.cosh s ^ 2)

theorem main : ∀ (τ r : ℝ), 0 < τ → τ ≤ r →
    bridgeArea τ r =
      Real.sqrt (1 - τ ^ 2 / r ^ 2) *
        (2 * (Real.pi * r ^ 2) + 2 * Real.pi * r * height τ r * deriv (height τ) r) := by
  sorry

end OMA.S_arxiv_2001_04240
