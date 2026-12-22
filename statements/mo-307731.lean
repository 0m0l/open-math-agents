import Mathlib

namespace OMA.S_mo_307731

/-- Explicit trace inequality on the 1D ball `B_r = [-r, r]` with boundary `∂B_r = {-r, r}`:
for any `r > 0` and `C^1` function `v` on `[-r, r]` with derivative `v'`,
`|v(r)| + |v(-r)| ≤ (1/r) ∫_{-r}^r |v(x)| dx + ∫_{-r}^r |v'(x)| dx`. -/
theorem main :
    ∀ (r : ℝ), 0 < r →
    ∀ (v v' : ℝ → ℝ),
      (∀ x ∈ Set.Icc (-r) r, HasDerivAt v (v' x) x) →
      ContinuousOn v' (Set.Icc (-r) r) →
      |v r| + |v (-r)| ≤
        (1 / r) * (∫ x in (-r)..r, |v x|) + ∫ x in (-r)..r, |v' x| := by
  sorry

end OMA.S_mo_307731
