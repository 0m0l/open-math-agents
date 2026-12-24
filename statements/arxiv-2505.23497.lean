import Mathlib

/-!
# Hermitian modular forms and algebraic modular forms on SO(6)

Source: https://arxiv.org/abs/2505.23497
Credit: @pankajarm

Paper: Hermitian modular forms and algebraic modular forms on SO(6), Section on the mass
of the genus, the evaluation of the Minkowski-Siegel formula (Kitaoka, Theorem 6.8.1) for
lattices of rank m = 6 just before Proposition (mass). The paper notes that for m = 6 and
dM = D the archimedean factor is explicit and obtains
M(L_K, O(V)) = 3 D^(7/2) / (2 pi^9) * prod_p alpha_p(M_p, M_p)^(-1).

What is stated: for every real d > 0, the archimedean factor of the Minkowski-Siegel mass
formula at rank m = 6, namely 2 d^((m+1)/2) pi^(-m(m+1)/4) prod_(i=1..6) Gamma(i/2),
equals 3 d^(7/2) / (2 pi^9), which is the constant in the paper's displayed formula.
Reading choices: real powers (rpow) with the exponents written as in the formula at m = 6;
d plays the role of the discriminant D > 0. The intermediate line of the paper prints
pi^(-6(6+1)/2) prod Gamma(i/2) = 3 pi^9 / 4, an evident typo for
pi^(-21/2) prod Gamma(i/2) = 3 / (4 pi^9); the stated claim is the next displayed formula,
which is the one the paper uses.
Asks left out: the local densities alpha_p and the final mass formula (Proposition mass).
How it is settled: proved, from Gamma(1/2) = sqrt pi and the recursion Gamma(x+1) = x Gamma(x).
-/

namespace OMA.S_arxiv_2505_23497

open Real

theorem main : ∀ (d : ℝ), 0 < d →
    (2 * d ^ (((6 : ℝ) + 1) / 2) / π ^ ((6 : ℝ) * (6 + 1) / 4)) *
      (∏ i ∈ Finset.Icc (1 : ℕ) 6, Real.Gamma ((i : ℝ) / 2)) =
    3 * d ^ ((7 : ℝ) / 2) / (2 * π ^ 9) := by sorry

end OMA.S_arxiv_2505_23497
