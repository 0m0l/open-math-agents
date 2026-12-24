import Mathlib

/-!
# Sarmah–Kalita's power-of-two congruence for a divisor convolution

Source: https://arxiv.org/abs/2612.14686 (Sarmah and Kalita, Conjecture 6.12)
Problem page: https://lefttosolve.com/p/arxiv-2612-14686-conj-6-12
Credit: @nlhoahiep

For `N ≥ 2` let `c(N) = ∑_{k ≥ 1, k² < N} (-1)^k d(N - k²)`, `d(m)` the number of positive divisors of `m`. Conjecture:
for every `n ≥ 2`, `c(2^n)` is congruent modulo 4 to `0, 1, 2, 1` according as `n ≡ 0, 1, 2, 3 (mod 4)`.
-/

namespace OMA.S_arxiv_2612_14686_conj_6_12

/-- `c(N) = ∑_{1 ≤ k, k² < N} (-1)^k d(N - k²)`. -/
def c (N : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ^ 2 < N), (-1) ^ k * ((N - k ^ 2).divisors.card : ℤ)

/-- The predicted residue of `c(2^n)` modulo 4. -/
def residue (n : ℕ) : ℤ :=
  if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 1

/-- Conjecture 6.12 of Sarmah and Kalita. -/
theorem main : ∀ n : ℕ, 2 ≤ n → c (2 ^ n) ≡ residue n [ZMOD 4] := by
  sorry

end OMA.S_arxiv_2612_14686_conj_6_12
