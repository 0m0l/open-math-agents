import Mathlib

/-!
# Mean oscillation over small intervals controls mean oscillation over long intervals (BMO on the circle)
Source: https://mathoverflow.net/questions/176720
The asker asks (Question 2) whether, for BMO on a torus, taking the supremum of the mean oscillation only
over cubes of diameter at most a small radius r gives "the same norm" as using all cubes up to the size of the
torus. We treat the one-dimensional case (the circle R/Z, whose cubes are intervals of length at most 1).
`osc u a b` is the mean oscillation of `u` over `[a,b]`. The claim: if the mean oscillation over every
interval of length at most `r` is at most `M`, then the mean oscillation over every interval of length at most 1
is at most `(10 + 16 / r) * M` (for any locally integrable `u`, in particular any periodic one). So the two
suprema define equivalent norms, with an explicit constant depending only on `r`.
-/

namespace OMA.S_mo_176720

/-- Average of `u` over `[a,b]`. -/
noncomputable def avg (u : ℝ → ℝ) (a b : ℝ) : ℝ := (b - a)⁻¹ * ∫ x in a..b, u x

/-- Mean oscillation of `u` over `[a,b]`. -/
noncomputable def osc (u : ℝ → ℝ) (a b : ℝ) : ℝ := (b - a)⁻¹ * ∫ x in a..b, |u x - avg u a b|

theorem main : ∀ (u : ℝ → ℝ), (∀ a b : ℝ, IntervalIntegrable u MeasureTheory.volume a b) →
    ∀ r M : ℝ, 0 < r → 0 ≤ M → (∀ c d : ℝ, c < d → d - c ≤ r → osc u c d ≤ M) →
    ∀ a b : ℝ, a < b → b - a ≤ 1 → osc u a b ≤ (10 + 16 / r) * M := by
  sorry

end OMA.S_mo_176720
