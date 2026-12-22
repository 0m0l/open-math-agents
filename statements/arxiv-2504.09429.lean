import Mathlib

/-!
# The central binomial coefficients are p-Lucas, and the degree of the truncation A_p

Source: https://arxiv.org/abs/2504.09429, Section 2.1.3 and the proof of Corollary 2.1.5
(Xavier Caruso, Florian Fürnsinn and Daniel Vargas-Montoya, "Galois groups of reductions
modulo p of D-finite series")

Section 2.1.3 studies the series f(x) = ∑ a_n x^n with a_n = C(2n, n)^2. For a prime p and
n = u + p v with 0 ≤ u < p the paper shows C(2n, n) ≡ C(2u, u) C(2v, v) (mod p), and hence
a_n ≡ a_u a_v (mod p), that is, f is p-Lucas. In the proof of Corollary 2.1.5 it notes that
C(2n, n) is divisible by p for p/2 ≤ n < p, so that for p > 2 the truncation
A_p(x) = ∑_{n < p} a_n x^n, viewed in F_p[x], has degree (p - 1)/2.

All four facts are stated together. The condition p/2 ≤ n is written as p ≤ 2 n. These are
supporting facts proved in the paper; the conjectures discussed in the paper are not what is
stated here.
-/

namespace OMA.S_arxiv_2504_09429

open Polynomial

/-- The truncation `A_p(x) = ∑_{n < p} C(2n, n)^2 x^n` of the series of Section 2.1.3, as a
polynomial over `ZMod p`. -/
noncomputable def truncation (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range p, C ((((2 * n).choose n) ^ 2 : ℕ) : ZMod p) * X ^ n

theorem main : ∀ p : ℕ, p.Prime →
    (∀ u v : ℕ, u < p →
      (2 * (u + p * v)).choose (u + p * v) ≡ (2 * u).choose u * (2 * v).choose v [MOD p]) ∧
    (∀ u v : ℕ, u < p →
      (2 * (u + p * v)).choose (u + p * v) ^ 2 ≡
        (2 * u).choose u ^ 2 * (2 * v).choose v ^ 2 [MOD p]) ∧
    (∀ n : ℕ, p ≤ 2 * n → n < p → p ∣ (2 * n).choose n) ∧
    (2 < p → (truncation p).natDegree = (p - 1) / 2) := by
  sorry

end OMA.S_arxiv_2504_09429
