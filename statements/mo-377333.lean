import Mathlib

/-!
# Quadratic exponential sums modulo prime powers
Source: https://mathoverflow.net/questions/377333
The asker wants to evaluate the sum over c in Z/q of exp(2 pi i f(c)/q) for f = a2 x^2 + a1 x + a0
when q = p^n is a prime power (the prime case is Theorem 5.33 of Lidl-Niederreiter).
Claim (p odd, p not dividing a2, h any integer with p^n | a1 - 2 a2 h, such an h always exists):
the sum equals e(a0 - a2 h^2) * p^(n/2) when n is even, and
e(a0 - a2 h^2) * p^((n-1)/2) * (quadratic Gauss sum modulo p) when n is odd,
where e(x) = exp(2 pi i x / p^n). This reduces the prime power case to the prime case.
-/

namespace OMA.S_mo_377333

/-- The additive character x -> exp(2 pi i x / N) on the integers. -/
noncomputable def e (N : ℕ) (x : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x / N)

theorem main : ∀ (p n : ℕ) (a2 a1 a0 h : ℤ), p.Prime → p ≠ 2 → ¬ ((p : ℤ) ∣ a2) → 1 ≤ n →
    ((p : ℤ) ^ n ∣ a1 - 2 * a2 * h) →
    (∑ c ∈ Finset.range (p ^ n), e (p ^ n) (a2 * c ^ 2 + a1 * c + a0)) =
      if Even n then
        (p : ℂ) ^ (n / 2) * e (p ^ n) (a0 - a2 * h ^ 2)
      else
        (p : ℂ) ^ (n / 2) * e (p ^ n) (a0 - a2 * h ^ 2) *
          ∑ c ∈ Finset.range p, e p (a2 * c ^ 2) := by
  sorry

end OMA.S_mo_377333
