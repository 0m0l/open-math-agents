import Mathlib

/-!
# Iwasawa Theory for p-torsion Class Group Schemes in Characteristic p

Source: https://arxiv.org/abs/2107.12555 (Jeremy Booher, Bryden Cais), the lemma labelled
lem:basicinvariants (section on ramification in towers), using the lemmas labelled
lem:breaks (part 1) and lem:genuslower, and the corollary labelled cor:anumberbasic.
Credit: @pankajarm

What is stated: the explicit formulas of lemma lem:basicinvariants for a basic Z_p-tower with
ramification invariant d over the projective line. The geometric inputs are taken as
hypotheses exactly as the paper uses them: the upper breaks are s(n) = d p^(n-1)
(first part of lem:basicinvariants, from the local Artin-Schreier-Witt theory); the lower break
d(n) is given by lem:breaks(1), d(n) = p^(n-1) s(n) - sum_{j=1}^{n-1} phi(p^j) s(j);
the genus g(n) satisfies the Riemann-Hurwitz formula of lem:genuslower with one branch
point, 2 g(n) - 2 = p^n (2 g(0) - 2) + sum_{i=1}^n phi(p^i) (s(i) + 1), and g(0) = 0
(the base is the projective line). The conclusion is the rest of lem:basicinvariants: for n >= 1,
d(n) = d (p^(2n-1) + 1)/(p + 1) and 2 g(n) - 2 = d p^(2n)/(p+1) - p^n - (p+1+d)/(p+1),
both written after multiplying by p + 1. Second part: the corollary labelled
cor:anumberbasic (the theorem announced in the introduction): for a basic Z_2-tower with
odd ramification invariant d and n > 1, a(T(n)) = d 2^(2n)/24 + (d+3)/12 if d = 1 mod 4
and d 2^(2n)/24 + (d-3)/12 if d = 3 mod 4 (multiplied by 24). Its inputs are again
hypotheses, as in the paper's proof: the lower break 3 d(n) = d (2^(2n-1) + 1) (first
part, p = 2) and the a-number formula of the corollary labelled cor:anumberformula for the
single branch point, a = (d(n) - 1)/4 if d(n) = 1 mod 4 and (d(n) + 1)/4 if d(n) = 3 mod 4
(its technical hypothesis holds for basic towers by the corollary labelled cor:ramhyp).
Reading choices: p is a prime, d a natural number; s, d(n) (here dd) and g are integer
sequences; phi is Nat.totient; the divisions by p + 1 are cleared.
Asks left out: the geometric facts themselves (total ramification only over infinity,
s(n) = d p^(n-1), Riemann-Hurwitz, the a-number formula cor:anumberformula) are
hypotheses, not derived; monodromy stability; the paper's conjectures for p > 2.
How it is settled: proved, by computing the geometric sums, in the proof file.
-/

namespace OMA.S_arxiv_2107_12555

theorem main : (∀ (p d : ℕ) (s dd g : ℕ → ℤ), p.Prime →
    (∀ n, 1 ≤ n → s n = (d : ℤ) * (p : ℤ) ^ (n - 1)) →
    (∀ n, 1 ≤ n → dd n = (p : ℤ) ^ (n - 1) * s n -
      ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.totient (p ^ j) : ℤ) * s j) →
    (∀ n, 2 * g n - 2 = (p : ℤ) ^ n * (2 * g 0 - 2) +
      ∑ i ∈ Finset.Icc 1 n, (Nat.totient (p ^ i) : ℤ) * (s i + 1)) →
    g 0 = 0 →
    ∀ n, 1 ≤ n →
      ((p : ℤ) + 1) * dd n = (d : ℤ) * ((p : ℤ) ^ (2 * n - 1) + 1) ∧
      ((p : ℤ) + 1) * (2 * g n - 2) =
        (d : ℤ) * (p : ℤ) ^ (2 * n) - ((p : ℤ) + 1) * (p : ℤ) ^ n - ((p : ℤ) + 1 + d)) ∧
    (∀ (d : ℕ) (dd a : ℕ → ℤ), Odd d →
      (∀ n, 1 ≤ n → 3 * dd n = (d : ℤ) * (2 ^ (2 * n - 1) + 1)) →
      (∀ n, 1 ≤ n → (dd n % 4 = 1 → 4 * a n = dd n - 1) ∧ (dd n % 4 = 3 → 4 * a n = dd n + 1)) →
      ∀ n, 1 < n →
        (d % 4 = 1 → 24 * a n = (d : ℤ) * 2 ^ (2 * n) + 2 * ((d : ℤ) + 3)) ∧
        (d % 4 = 3 → 24 * a n = (d : ℤ) * 2 ^ (2 * n) + 2 * ((d : ℤ) - 3))) := by
  sorry

end OMA.S_arxiv_2107_12555
