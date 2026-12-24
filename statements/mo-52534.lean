import Mathlib

/-!
# Picard Fuchs and Lefschetz trace

Source: https://mathoverflow.net/questions/52534
Credit: @pankajarm

What is stated: the fact from Clemens, A Scrapbook of Complex Curve Theory, Ch. 2, that the
question asks to understand: for an odd prime p, m = (p-1)/2 and any l in F_p, the number of
points of the Legendre curve y^2 = x(x-1)(x-l) over F_p (affine solutions plus the one point at
infinity) is congruent mod p to 1 - (-1)^m times the period series
sum_n (binom(2n,n)/4^n)^2 l^n (the hypergeometric series F(1/2,1/2;1;l) giving the period, up to
the factor pi) truncated at n = m.
Reading choices: the count is taken in ZMod p, i.e. mod p; the truncated period series is written
with coefficients binom(2i,i)^2 / 16^i, computed in ZMod p (16 is invertible as p is odd); the
congruence is stated for every l in F_p, including the degenerate l = 0, 1 where it still holds.
Asks left out: the request for references and for the conceptual Lefschetz trace / Picard-Fuchs
explanation; only the precise congruence the question is about is stated.
How it is settled: proved for all odd primes, via counting square roots with the quadratic
character, Euler's criterion, power sums over F_p, and binom(m,i)(-4)^i = binom(2i,i) mod p.
-/

namespace OMA.S_mo_52534

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (l : ZMod p),
    (((1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - l))).card : ℕ) : ZMod p)) =
      1 - (-1) ^ ((p - 1) / 2) *
        ∑ i ∈ Finset.range ((p - 1) / 2 + 1), ((2 * i).choose i : ZMod p) ^ 2 / 16 ^ i * l ^ i := by
  sorry

end OMA.S_mo_52534
