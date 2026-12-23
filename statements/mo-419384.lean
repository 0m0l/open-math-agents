import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# MO-419384: A uniform explicit bound for the truncated zeta Dirichlet series

Source: https://mathoverflow.net/questions/419384
Credit for the Lean statement: @whyqqe

The primary question asks for an alternative derivation of the classical
Hardy–Littlewood estimate, preferably using Euler–Maclaurin of bounded order.
The remaining questions ask about uniformity over the full right half-plane and
about an explicit constant. This statement makes the estimate in those questions
quantitative, with constant 6 and with the boundary Re s = 0 included. The condition
on the imaginary part is symmetric by complex conjugation. The pole s = 1 is
excluded, and the truncation parameter is real with x ≥ 1.

The proposed bounded-order route is first-order Euler–Maclaurin with a Fourier
representation of the Bernoulli error, followed by a contour deformation giving
the Hermite/Abel–Plana integral. The theorem records the resulting bound.
Titchmarsh, Theorem 4.11, gives the classical estimate. Arias de Reyna
(arXiv:2406.16667) gives a separate explicit estimate on a narrower range.
-/

open scoped BigOperators

namespace OMA.S_mo_419384

theorem main :
    ∀ (x : ℝ), 1 ≤ x → ∀ s : ℂ, s ≠ 1 → 0 ≤ s.re → |s.im| ≤ 6 * x →
      ‖riemannZeta s -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s)) -
          (x : ℂ) ^ (1 - s) / (s - 1)‖ ≤
        6 * x ^ (-s.re) := by
  sorry

end OMA.S_mo_419384
