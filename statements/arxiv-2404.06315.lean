import Mathlib

/-!
# Two binomial sums counting constituents in Ding's wall-crossing remark

Source: https://arxiv.org/abs/2404.06315, Remark Rk-mult (Yiwen Ding, "Towards the wall-crossing
of locally Q_p-analytic representations of GL_n(K) for a p-adic field K"), in the section
"Wall-crossing and Hodge filtration", right after the conjecture "Multiplicities".

The remark counts the expected irreducible constituents with two binomial sums and states their
closed forms: for every natural number d (the paper's d_K = [K : Q_p]),
  sum_{i=0}^{d} (d + 1 - i) binom(d, i) = 2^d + d 2^(d-1),
  sum_{i=0}^{d} (d + 1 - i) 2^i binom(d, i) = 3^d + d 3^(d-1).
Both sides are natural numbers; the sums run over Finset.range (d + 1), where d + 1 - i never
truncates, and at d = 0 the terms d 2^(d-1) and d 3^(d-1) are 0 (any value of 2^(d-1) works).

Credit: @yhay81

Not stated: the representation-theoretic content of the remark (that these numbers count the
irreducible constituents of pi(D)^* and pi(Delta, lambda)^*), and the paper's conjectures.
-/

namespace OMA.S_arxiv_2404_06315

theorem main : ∀ d : ℕ,
    (∑ i ∈ Finset.range (d + 1), (d + 1 - i) * d.choose i) = 2 ^ d + d * 2 ^ (d - 1) ∧
    (∑ i ∈ Finset.range (d + 1), (d + 1 - i) * 2 ^ i * d.choose i) = 3 ^ d + d * 3 ^ (d - 1) := by
  sorry

end OMA.S_arxiv_2404_06315
