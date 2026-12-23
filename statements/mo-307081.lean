import Mathlib

/-!
# Order of vanishing of a difference of sums of powers of p-th roots of unity
Source: https://mathoverflow.net/questions/307081

The asker takes two distinct sets `X`, `Y` of `p`-th roots of unity with `|X| = |Y| = n`,
puts `f(t) = ∑_{x ∈ X} x^t - ∑_{y ∈ Y} y^t` (with `x^t = exp (t * Log x)`, the principal branch,
which is what `Complex.cpow` is), writes `f(t) = a t^k + o(t^k)` as `t → 0`, and asks which values `k`
can take, in terms of `p` and `n`.

Claim proved here: such a `k` always exists, `1 ≤ k ≤ n` (the bound does not depend on `p`),
`k` is exactly the first index `j ≥ 1` at which the power sums `∑ (Log x)^j` of the two sets differ,
and the leading coefficient is `a = (∑ (Log x)^k - ∑ (Log y)^k) / k!` (nonzero).
The upper bound `k ≤ n` is the Newton-identities (Prouhet-Tarry-Escott) mechanism: `n` equal power sums
of two `n`-element sets force the sets to coincide.
-/

namespace OMA.S_mo_307081

open Asymptotics Filter

theorem main : ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (X Y : Finset ℂ),
    (∀ x ∈ X, x ^ p = 1) → (∀ y ∈ Y, y ^ p = 1) → X.card = Y.card → X ≠ Y →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ X.card ∧
      (∀ j : ℕ, 1 ≤ j → j < k → ∑ x ∈ X, Complex.log x ^ j = ∑ y ∈ Y, Complex.log y ^ j) ∧
      (∑ x ∈ X, Complex.log x ^ k ≠ ∑ y ∈ Y, Complex.log y ^ k) ∧
      (fun t : ℝ => (∑ x ∈ X, x ^ (t : ℂ) - ∑ y ∈ Y, y ^ (t : ℂ)) -
          ((∑ x ∈ X, Complex.log x ^ k - ∑ y ∈ Y, Complex.log y ^ k) / (k.factorial : ℂ))
            * (t : ℂ) ^ k) =o[nhds 0] (fun t : ℝ => t ^ k) := by
  sorry

end OMA.S_mo_307081
