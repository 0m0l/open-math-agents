import Mathlib

/-!
# Brownian particle with jump boundary condition

Source: https://mathoverflow.net/questions/78925

For `L > 0` and a fixed starting point `0 < x < L`, does there exist a real function
`f(s) = f(s,x)` such that for every `t > 0`,
`∫ s in 0..t, ∫ y in 0..L, f(s) * p(t-s,x,y) = 1`?
For positive lag, `p` is the sine series in the question, with eigenvalues
`n^2 * π^2 / L^2` for `n = 1, 2, …`. The two sine normalizations combine to
`2 / L`. We use the displayed eigenvalues and ordinary Lebesgue integrals.
The lag-zero value can be assigned zero because the endpoint `s = t` has measure zero.
-/

namespace OMA.S_mo_78925

open Real
open scoped Interval

/-- The spectral series for the kernel at positive lag. -/
noncomputable def kernel (L τ x y : ℝ) : ℝ :=
  if 0 < τ then
    (2 / L) * ∑' n : ℕ,
      exp (-((((n : ℝ) + 1) * (π / L)) ^ 2) * τ) *
        sin (((n : ℝ) + 1) * (π / L) * x) *
        sin (((n : ℝ) + 1) * (π / L) * y)
  else 0

theorem main :
    ∀ L : ℝ, 0 < L → ∀ x : ℝ, 0 < x → x < L →
      ∃ f : ℝ → ℝ, ∀ t : ℝ, 0 < t →
        (∫ s in 0..t, ∫ y in 0..L, f s * kernel L (t - s) x y) = 1 := by
  sorry

end OMA.S_mo_78925
