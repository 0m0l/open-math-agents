import Mathlib

/-!
# Asymptotic expansion of an integral with reciprocal Gamma function
Source: https://mathoverflow.net/questions/211156
Credit: @jaredwilder

READING CHOICES:
- Use Mathlib real Gamma with its convention Gamma(0)=0.
- The original n≥1 positive integer parameter is represented as Nat; the
  limit is taken over n→infinity so finitely many initial values do not matter.
- The original integral uses the real power n^(x-1) and interval from 0 to 1.
- Claim the leading asymptotic from the MathOverflow comments:
  I_n ~ 1/(log n)^2, equivalently I_n*(log n)^2 tends to 1.
- No higher order expansion is claimed here.
-/

namespace OMA.S_mo_211156

noncomputable def I (n : ℕ) : ℝ :=
  -∫ x in (0 : ℝ)..1,
    (n : ℝ) ^ (x - 1) / Real.Gamma (x - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => I n * (Real.log (n : ℝ)) ^ 2)
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_211156
