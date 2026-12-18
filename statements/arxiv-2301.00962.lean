import Mathlib

/-!
# Monomials of a given weight for the plane curve x^p = y^q

Source: https://arxiv.org/abs/2301.00962, Lemma 5.1 (Francis Bischoff, "The derived moduli stack
of logarithmic flat connections")

Let p < q be relatively prime positive integers and give the variables of the polynomial ring in
x, y the weights |x| = q and |y| = p (the weights of the Euler vector field of f = x^p - y^q).
Every integer w can be written as w = a q + b p + c q p with integers 0 ≤ a < p, 0 ≤ b < q and c.
Lemma 5.1 says that the space O_w of polynomials of weight w has dimension max(c, -1) + 1, with
basis the monomials x^(a + c p) y^b, x^(a + (c - 1) p) y^(b + q), ..., x^a y^(b + c q).

Modelling notes. The monomials x^i y^j of weight w, i.e. with q i + p j = w, always form a basis of
O_w, so the lemma is exactly a statement about the set of exponent pairs (i, j) of natural numbers
with q i + p j = w, and that is what is stated here: this set equals the set of the pairs
(a + k p, b + (c - k) q) for natural numbers k ≤ c (the exponents of the listed basis, indexed
from the right; the set is empty when c < 0), and its cardinality is max(c, -1) + 1. The
subtraction `c.toNat - k` is only used when 0 ≤ k ≤ c, where it is the true difference. The paper
states the lemma without proof. The conjecture discussed in the abstract of the paper is not
what is stated here.
-/

namespace OMA.S_arxiv_2301_00962

theorem main : ∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q →
    ∀ a b : ℕ, a < p → b < q → ∀ c : ℤ,
      ({m : ℕ × ℕ | (q * m.1 + p * m.2 : ℤ) = a * q + b * p + c * q * p} =
          {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)}) ∧
        ({m : ℕ × ℕ | (q * m.1 + p * m.2 : ℤ) = a * q + b * p + c * q * p}.ncard : ℤ) =
          max c (-1) + 1 := by
  sorry

end OMA.S_arxiv_2301_00962
