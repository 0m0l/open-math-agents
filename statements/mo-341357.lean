import Mathlib

/-!
# Hecke eigenvalues `c ≡ 2 (mod 4)` under the Hasse bound: the arithmetic in the comments

Source: https://mathoverflow.net/questions/341357, comments under the answer (score 1). The answer
takes elliptic curves over an imaginary quadratic field `K` with rational `4`-torsion, for which
the Fourier coefficients satisfy `c(𝒫) ≡ 2 (mod 4)`. The comments then use the Hasse bound
`|c(𝒫)| ≤ 2 √N(𝒫)`: "the congruence can never happen for nonzero `c(𝒫)` unless `N(𝒫) ≤ 4`"
(congruence mod `N(𝒫)`), and, for the congruence mod the residue characteristic `p`, "the mod `p`
congruence can only happen for inert primes when `c(𝒫)` is exactly `± 2p`".

Stated here, over the integers, with the Hasse bound written as `c² ≤ 4N` and the congruences
taken as hypotheses:
1. if `N ≥ 1`, `c² ≤ 4N`, `N ∣ c` and `c ≠ 0`, then `N ≤ 4`;
2. for an odd prime `p`, a split (degree-one) prime has `N(𝒫) = p`: there is no `c` with
   `c² ≤ 4p`, `c ≡ 2 (mod 4)` and `p ∣ c`;
3. for an odd prime `p`, an inert prime has `N(𝒫) = p²`: if `c² ≤ 4p²`, `c ≡ 2 (mod 4)` and
   `p ∣ c`, then `c = 2p` or `c = -2p`.

Credit: @yhay81

Not stated: the modular-form and elliptic-curve input (the Hasse bound, the congruence
`c(𝒫) ≡ 2 (mod 4)` from the `4`-torsion, ramified primes above `2`), and the question's main
problem (infinitely many vanishing coefficients of weight-2 Bianchi forms).
-/

namespace OMA.S_mo_341357

theorem main :
    (∀ c N : ℤ, 1 ≤ N → c ^ 2 ≤ 4 * N → N ∣ c → c ≠ 0 → N ≤ 4) ∧
    (∀ (p : ℕ) (c : ℤ), p.Prime → p ≠ 2 → c ^ 2 ≤ 4 * p → c % 4 = 2 → ¬ (p : ℤ) ∣ c) ∧
    (∀ (p : ℕ) (c : ℤ), p.Prime → p ≠ 2 → c ^ 2 ≤ 4 * (p : ℤ) ^ 2 → c % 4 = 2 → (p : ℤ) ∣ c →
      c = 2 * p ∨ c = -2 * p) := by
  sorry

end OMA.S_mo_341357
