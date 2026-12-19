import Mathlib

/-!
# A ratio of limits for the nearest Riemann zeta zero

Source: https://mathoverflow.net/questions/368533
Credit: @FahadSirafy

The adjacent coefficients at indices `m` and `m + 1` are respectively the
source's `h(z, m + 2)` and `g(z, m + 2)`. The inner limit is along real
`c` approaching `1`. The ratio assertion assumes a unique nearest zero
and eventually nonzero denominators.
-/

open Filter Topology
open scoped BigOperators

namespace OMA.S_mo_368533

/-- The finite-difference expression before taking the inner limit. -/
noncomputable def difference (z : ℂ) (m : ℕ) (c : ℝ) : ℂ :=
  ((-1 : ℂ) ^ m * riemannZeta (c : ℂ) ^ m / (m.factorial : ℂ)) *
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ j * (m.choose j : ℂ) /
        riemannZeta (z + ((c : ℂ) - 1) * (j : ℂ))

/-- A zero excludes the pole at `1`. Trivial zeros are included. -/
def IsZetaZero (z : ℂ) : Prop := z ≠ 1 ∧ riemannZeta z = 0

theorem main : ∀ (s : ℝ) (ρ : ℂ),
    let z := Complex.I * (s : ℂ)
    ¬ IsZetaZero z → IsZetaZero ρ →
    (∀ w : ℂ, IsZetaZero w → w ≠ ρ → ‖z - ρ‖ < ‖z - w‖) →
    ∃ a : ℕ → ℂ,
      (∀ m : ℕ, Tendsto (difference z m) (𝓝[≠] (1 : ℝ)) (𝓝 (a m))) ∧
      ((∀ᶠ m : ℕ in atTop, a (m + 1) ≠ 0) →
        Tendsto (fun m : ℕ => z + a m / a (m + 1)) atTop (𝓝 ρ)) := by
  sorry

end OMA.S_mo_368533
