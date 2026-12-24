import Mathlib
/-! # Normalisation in fractional integration and Brownian motion
Source: https://mathoverflow.net/questions/293429
The Type I kernel as printed (with a plus sign) is not square integrable,
so it does not define a deterministic-kernel Wiener integral. -/
namespace OMA.S_mo_293429
 theorem main : ∀ α t : ℝ, -(1 / 2 : ℝ) < α → 0 < t →
    ¬ MeasureTheory.IntegrableOn
      (fun s : ℝ => ((t - s) ^ α + (max (-s) 0) ^ α) ^ (2 : ℕ))
      (Set.Iio t) := by sorry
end OMA.S_mo_293429
