import Mathlib

/-!
# Controlling diameter ratios in Hausdorff covers

Source: https://mathoverflow.net/questions/244559

The post asks how slowly the ratio of largest to smallest diameter can grow
as the maximum diameter tends to zero. No upper rate in the maximum diameter
works uniformly over compact metric spaces of zero Hausdorff measure. This
holds even for perfect compact subsets of the real line and for every
exponent above one. The rate is an arbitrary positive function that may grow
as the maximum diameter decreases. The inequality is written without division
so that it also covers families containing a set of diameter zero.
-/

namespace OMA.S_mo_244559

open Set MeasureTheory

/-- For every proposed rate there is a compact perfect set on which every
cover at every sufficiently small positive scale violates that rate. The
cover sets are subsets of `X`, so their ambient diameters equal their
intrinsic diameters. The conclusion applies in particular to finite covers
by relatively open balls, regardless of the sum of their diameter powers. -/
theorem main :
    ∀ G : ℝ → ℝ, AntitoneOn G (Ioi 0) → (∀ r : ℝ, 0 < r → 0 < G r) →
      ∃ X : Set ℝ, IsCompact X ∧ Perfect X ∧ X.Nonempty ∧
        (∀ s : ℝ, 1 < s → μH[s] X = 0) ∧
        ∀ (r : ℝ), 0 < r → r < 1 / 4 → ∀ C : Finset (Set ℝ),
          (⋃ U ∈ C, U) = X → (∀ U ∈ C, Metric.diam U ≤ r) →
          ∃ U ∈ C, G r * Metric.diam U < r := by sorry

end OMA.S_mo_244559
