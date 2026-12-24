import Mathlib

/-!
# Some specific case of the abc-conjecture related to the Mason-Stothers proof of Serge Lang for polynomials?

Source: https://mathoverflow.net/questions/467537
Credit: @thomasfredrickson

The question: for natural numbers `m, n` with `gcd(m, n) = 1` and `W(m, n) ≠ 0`, can it be proved that
`|rad(g(x))|_{x=0}| * |W(m, n)| / (m n) ≤ rad(m + n)^2 * rad(m n)`, where `g = f_m + f_n`?

Formalization notes (conventions of the post):
* `arithDeriv n = n' = ∑_{p ∣ n} v_p(n) * n / p` is the arithmetic derivative (so `n' = n * ∑ v_p(n)/p`).
* `W m n = m' n - m n'` (an integer) is the Wronskian of the arithmetic derivative.
* `fPoly n = ∏_{p ∣ n} (X + p)^{v_p(n)}`, a polynomial with complex coefficients.
* `natRad n = ∏_{p ∣ n} p` is the radical of a natural number.
* `polyRad g = ∏_{α} (X - α)`, the product over the distinct complex roots `α` of `g`.
* Natural numbers are taken positive, as the post intends. This is the question as first posed in the post;
  a later edit adds a separate question (whether infinitely many pairs satisfy a related set of
  assumptions), which is not formalized here.
-/

namespace OMA.S_mo_467537

open Polynomial

/-- The arithmetic derivative `n' = ∑_{p ∣ n} v_p(n) * (n / p)`. -/
noncomputable def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- The Wronskian `W(m, n) = m' n - m n'`. -/
noncomputable def W (m n : ℕ) : ℤ :=
  (arithDeriv m : ℤ) * n - (m : ℤ) * arithDeriv n

/-- `f_n(x) = ∏_{p ∣ n} (x + p)^{v_p(n)}`. -/
noncomputable def fPoly (n : ℕ) : ℂ[X] :=
  ∏ p ∈ n.primeFactors, (X + C (p : ℂ)) ^ (n.factorization p)

/-- The radical of a natural number: the product of its distinct prime factors. -/
def natRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- The radical of a complex polynomial: `∏ (X - α)` over its distinct roots `α`. -/
noncomputable def polyRad (g : ℂ[X]) : ℂ[X] :=
  ∏ α ∈ g.roots.toFinset, (X - C α)

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → Nat.gcd m n = 1 → W m n ≠ 0 →
    ‖(polyRad (fPoly m + fPoly n)).eval 0‖ * (|(W m n : ℝ)| / ((m : ℝ) * n)) ≤
      ((natRad (m + n) : ℝ)) ^ 2 * (natRad (m * n) : ℝ) := by
  sorry

end OMA.S_mo_467537
