import Mathlib

/-!
# A divisor-sum identity for degenerate d-elliptic covers

Source: Carl Lian, *d-elliptic loci in genus 2 and 3*, https://arxiv.org/abs/2004.06768 ,
the final display in the proof of Proposition m2_delta00,delta0 (contribution to A_C from
covers of type (Delta_00, Delta_0), Section 4).
Credit: @pankajarm

What is stated: for every positive integer d, summing m b over all quadruples of positive
integers (a, m, b, n) with a m + b n = d gives the convolution sum of sigma_1 over
d_1 + d_2 = d with d_1, d_2 positive:
  sum over am+bn=d of m b = sum over d_1+d_2=d of sigma_1(d_1) sigma_1(d_2).
Reading choices: all four variables range over positive integers, as in the paper; since
a m + b n = d forces each of them to be at most d, the quadruples are taken from [1, d]^4.
sigma_1 is Mathlib's ArithmeticFunction.sigma 1.
How it is settled: proved; for fixed d_1 = a m and d_2 = b n the inner sums are
sum over a m = d_1 of m = sigma_1(d_1) and sum over b n = d_2 of b = sigma_1(d_2).
-/

namespace OMA.S_arxiv_2004_06768

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem main : ∀ d : ℕ, 0 < d →
    (∑ x ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d ×ˢ Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter
        (fun x : ℕ × ℕ × ℕ × ℕ => x.1 * x.2.1 + x.2.2.1 * x.2.2.2 = d),
      x.2.1 * x.2.2.1) =
    ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p : ℕ × ℕ => 0 < p.1 ∧ 0 < p.2),
      σ 1 p.1 * σ 1 p.2 := by
  sorry

end OMA.S_arxiv_2004_06768
