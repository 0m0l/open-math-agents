import Mathlib

/-!
# A countable sum of poles with logarithmic growth (large N gauge theory)

Source: https://mathoverflow.net/questions/53067

In large `N` gauge theory the two-point function is a sum of simple poles with positive residues,
`Π(q) = Σ_i r_i / (q² - m_i²)`, while perturbation theory gives `Π ~ c log Q²` as `Q² = -q² → ∞`.
Since a finite sum of poles stays bounded, infinitely many poles are needed.  The asker wants to
know whether a *countable* (discrete, strictly increasing) set of poles can do this.

Because `Σ r_i / (Q² + m_i²)` itself diverges for logarithmic growth, the sum is understood with
one subtraction (a constant per pole), as is standard in the physics literature:
`Π(s) = Σ_i r_i (1/(s + μ_i) - 1/μ_i)`, `s = Q²`, `μ_i = m_i²`.

Claim: for every `c > 0` there are strictly increasing positive `μ_i = m_i²` and positive
residues `r_i` such that this subtracted series converges for every `s > 0` and
`Π(s) / log s → -c` as `s → ∞` (the sign comes from the subtraction; `-Π ~ c log Q²`).
So a countable set of poles is consistent with the logarithmic asymptotics.
(The explicit example is `μ_i = i + 1`, `r_i = c`, the digamma function.)
-/

namespace OMA.S_mo_53067

open Filter Topology

theorem main : ∀ c : ℝ, 0 < c → ∃ μ r : ℕ → ℝ, StrictMono μ ∧ (∀ i, 0 < μ i) ∧ (∀ i, 0 < r i) ∧
    (∀ s : ℝ, 0 < s → Summable fun i => r i * (1 / (s + μ i) - 1 / μ i)) ∧
    Tendsto (fun s : ℝ => (∑' i, r i * (1 / (s + μ i) - 1 / μ i)) / Real.log s) atTop
      (𝓝 (-c)) := by
  sorry

end OMA.S_mo_53067
