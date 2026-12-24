import Mathlib

/-!
# Two factorial quotients from the divided power maps, and their p-adic valuations

Source: https://arxiv.org/abs/2307.03037, Lemma 1.1, the two computations with Legendre's Theorem
in its proof (Rudolf Tange, "Invariants in divided power algebras")

In a divided power algebra the divided power maps satisfy
gamma_i(gamma_j(x)) = ((i j)! / ((j!)^i i!)) gamma_{i j}(x). The proof of Lemma 1.1 (the span of
the divided power monomials of degree at least 2 with all exponents below p is stable under all
divided power maps in characteristic p) rests on two facts about these integer coefficients for a
prime p, both obtained there from Legendre's Theorem:

* for every i, the integer (p^(i+1))! / (((p^i)!)^p p!) is nonzero mod p;
* for 2 ≤ j < p, the integer (j p)! / ((j!)^p p!) has p-adic valuation j - 1, which is at least 1,
  so that this integer is zero mod p.

Both are stated here, for every prime p, together with the divisibility that makes each quotient
an integer, so that the natural number division below is exact.

Modelling notes: only these two arithmetic steps are formalized, not Lemma 1.1 itself, whose
statement is about the divided power algebra of a vector space. The conjecture of the paper (the
restriction property for the truncated coordinate ring) is not what is stated here.
-/

namespace OMA.S_arxiv_2307_03037

theorem main : ∀ p : ℕ, p.Prime →
    (∀ i : ℕ,
      (Nat.factorial (p ^ i)) ^ p * Nat.factorial p ∣ Nat.factorial (p ^ (i + 1)) ∧
      ¬ p ∣ Nat.factorial (p ^ (i + 1)) / ((Nat.factorial (p ^ i)) ^ p * Nat.factorial p)) ∧
    (∀ j : ℕ, 2 ≤ j → j < p →
      (Nat.factorial j) ^ p * Nat.factorial p ∣ Nat.factorial (j * p) ∧
      padicValNat p (Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p)) = j - 1 ∧
      p ∣ Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p)) := by
  sorry

end OMA.S_arxiv_2307_03037
