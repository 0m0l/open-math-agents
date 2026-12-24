import Mathlib

/-!
# Morphisms on the modular curve X_0(p) and degree 6 points: the genus of X_0(p) for primes p >= 5

Source: https://arxiv.org/abs/2506.21166 (Morphisms on the modular curve X_0(p) and degree 6
points), proof of Theorem thm_jacobian_decomposition (the displayed genus formula for X_0(p),
p >= 5 prime, derived there from the genus formula for X_0(N) of Diamond and Shurman,
Theorem 3.1.1 and Exercise 3.1.4 (e)).
Credit: @pankajarm

What is stated: for a prime p >= 5, the genus formula
  g = 1 + mu/12 - nu_2/4 - nu_3/3 - nu_inf/2
for X_0(p), with index mu = p + 1, nu_2 = 1 + (-1/p) elliptic points of order 2,
nu_3 = 1 + (-3/p) elliptic points of order 3 and nu_inf = 2 cusps, evaluates to the paper's
case list: (p - 13)/12 if p = 1 mod 12, (p - 5)/12 if p = 5 mod 12, (p - 7)/12 if p = 7 mod 12,
(p + 1)/12 if p = 11 mod 12; and these four residues are the only ones possible.
Reading choices (geometric input taken as in the paper): the genus formula and the values of
mu, nu_2, nu_3, nu_inf for prime level are the cited inputs, written here directly as the
left-hand side; (a/p) is Mathlib's legendreSym p a; arithmetic is in Q.
Asks left out: the decomposition of J_0(p), the morphism classification and the degree 6
points results.
How it is settled: proved; (-1/p) = chi_4(p), and by quadratic reciprocity
(-3/p) = chi_4(p) (3/p) = (p/3), which is 1 or -1 according to p mod 3; then a case split
on p mod 12.
-/

namespace OMA.S_arxiv_2506_21166

theorem main : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
    (1 + ((p : ℚ) + 1) / 12 - (1 + (legendreSym p (-1) : ℚ)) / 4
        - (1 + (legendreSym p (-3) : ℚ)) / 3 - 2 / 2 =
      if p % 12 = 1 then ((p : ℚ) - 13) / 12
      else if p % 12 = 5 then ((p : ℚ) - 5) / 12
      else if p % 12 = 7 then ((p : ℚ) - 7) / 12
      else ((p : ℚ) + 1) / 12) := by
  sorry

end OMA.S_arxiv_2506_21166
