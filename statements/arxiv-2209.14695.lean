import Mathlib

/-!
# Non-abelian Hodge moduli spaces and homogeneous affine Springer fibers

Roman Bezrukavnikov, Pablo Boixeda Alvarez, Michael McBreen, Zhiwei Yun, *Non-abelian Hodge
moduli spaces and homogeneous affine Springer fibers*, Lemma l:dimA (dimension of the
Hitchin base) together with the type A example of homogeneous elements of slope d/n.
https://arxiv.org/abs/2209.14695

Credit: @pankajarm

What is stated: Lemma l:dimA says dim A_psi = (1/2)(d|Phi|/m - r + dim t^w), and its proof
computes dim A_psi = sum over i of floor(d(d_i - 1)/m), so the lemma amounts to the identity
sum_i floor(d(d_i - 1)/m) = (1/2)(d|Phi|/m - r + dim t^w).
We state this identity in the case G = SL_n with slope d/n (the paper's example):
m = n, the degrees are d_i = 2, ..., n (so d_i - 1 runs over 1, ..., n-1),
|Phi| = n(n-1), r = n - 1, and w is a Coxeter element, so dim t^w = 0. The identity becomes
2 * sum_{j=0}^{n-1} floor(d j / n) = (d - 1)(n - 1) for d at least 1 coprime to n
(the j = 0 term is zero).
Reading choices: natural numbers with floor division; n at least 1 and d at least 1,
gcd(d, n) = 1 as in the paper.
-/

namespace OMA.S_arxiv_2209_14695

theorem main : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → Nat.Coprime d n →
    2 * ∑ i ∈ Finset.range n, d * i / n = (d - 1) * (n - 1) := by
  sorry

end OMA.S_arxiv_2209_14695
