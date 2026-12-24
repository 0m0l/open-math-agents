import Mathlib

/-!
# Positivity of the odd-parity part of the theta-function sum S(k) at every modulus

Source: https://lefttosolve.com/p/theta-sum-odd-part-positive-for-every-modulus (the community
proposal of Surjyendu Ray: the question) extending Conjecture 1.1 of https://arxiv.org/abs/2501.03234
(B. C. Berndt, R. N. Bhat, J. L. Meyer, L. Xie and A. Zaharescu, An Arithmetic Sum Associated with
the Classical Theta Function, for the sums `S(h, k)` and `S(k)`)

For integers `h ≥ 1` and `k ≥ 2` let
`S(h, k) = ∑_{j=1}^{k-1} (-1)^(j + 1 + ⌊h j / k⌋)`
(a Hardy sum; it occurs in the transformation formula of the classical theta function `θ₃`), and
let
`A(k) = ∑_{1 ≤ h ≤ k-1, h + k odd} S(h, k)`.
Is `A(k) > 0` for every integer `k ≥ 2`?

Equivalent form given by the proposal: let `S(k) = ∑_{h=1}^{k-1} S(h, k)`, let
`P(k) = ∑_{i=1}^{k} gcd(i, k)` be Pillai's gcd-sum function, let `v₂(k)` be the exponent of `2` in
`k`, and put `ε_k = 1` for odd `k` and `ε_k = 0` for even `k`. For every `k ≥ 2` one has
`S(k) = A(k) + k - 1 + ε_k / 2 - P(k) / (v₂(k) + 2)`, so the question asks whether
`S(k) > k - 1 + ε_k / 2 - P(k) / (v₂(k) + 2)` for every `k ≥ 2`. For a prime `k` the right-hand
side is `0` and `A(k) = S(k)`, so for odd primes this is Conjecture 1.1 of the paper: `S(p) > 0`.

Conventions:
- The yes/no question is stated in the positive, as the proposal conjectures it (it reports exact
  computation of `A(k) > 0` for all `2 ≤ k ≤ 100000`, and the note it cites states the question as
  a conjecture).
- `h`, `j` and `k` are natural numbers. The source's range of integers `k ≥ 2` is the hypothesis
  `2 ≤ k`; `S h k` is defined for all `h` and `k` but only used with `1 ≤ h ≤ k - 1`.
- The ranges `1 ≤ j ≤ k - 1` and `1 ≤ h ≤ k - 1` are `Finset.Ico 1 k`. The condition `h + k odd`
  is `Finset.filter` with Mathlib's `Odd (h + k)` in `ℕ`, so `A(k)` runs over the odd `h` for even
  `k` and over the even `h` for odd `k`.
- `⌊h j / k⌋` is the natural-number division `h * j / k`: for `h, j ≥ 0` and `k ≥ 1` it equals the
  floor of the rational quotient (`Nat.floor_div_eq_div`). It is nonnegative, so the exponent
  `j + 1 + ⌊h j / k⌋` is a natural number and `(-1 : ℤ) ^ (j + 1 + h * j / k)` is the source's
  sign. `S h k` agrees with `Arxiv.«2501.03234».S'` of formal-conjectures, which writes the floor
  as `⌊(h * j : ℚ) / k⌋₊`.
- `S h k` and `A k` take values in `ℤ`, and `A(k) > 0` is the strict inequality `0 < A k` in `ℤ`.

Not stated here: the equivalent form above (equivalent to `main` through the stated identity, which
the proposal attributes to a separate note), and the proposal's background results and evidence.

Credit: @cenyejinxi
-/

namespace OMA.S_theta_sum_odd_part_positive_for_every_modulus

/-- The Hardy sum `S(h, k) = ∑_{j=1}^{k-1} (-1)^(j + 1 + ⌊h j / k⌋)`, with the floor written as
natural-number division. -/
def S (h k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

/-- The odd-parity part `A(k) = ∑_{1 ≤ h ≤ k-1, h + k odd} S(h, k)` of `S(k)`. -/
def A (k : ℕ) : ℤ :=
  ∑ h ∈ (Finset.Ico 1 k).filter (fun h => Odd (h + k)), S h k

theorem main : ∀ k : ℕ, 2 ≤ k → 0 < A k := by
  sorry

end OMA.S_theta_sum_odd_part_positive_for_every_modulus
