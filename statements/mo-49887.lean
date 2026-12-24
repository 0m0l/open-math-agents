import Mathlib

/-!
# Vanishing of mu_{p^n} on reduced F_p-algebras vs non-reduced and prime-to-p cases

Source: https://mathoverflow.net/questions/49887 (third and fourth comments on the question).

The third comment observes that on any reduced F_p-scheme, the sheaves mu_{p^n} vanish (so the
Tate twist is degenerate in characteristic p), contrasting with prime-to-p torsion coefficients.
The fourth comment asks about Z-coefficients where p is neither invertible nor nilpotent.

This formalizes:
1. For any prime p, natural number n, and reduced commutative ring R of characteristic p,
   every unit u in R^x satisfying u^(p^n) = 1 equals 1.
2. Non-reduced contrast: in the dual numbers F_p[e]/(e^2) = TrivSqZeroExt (ZMod p) (ZMod p),
   the unit 1 + e is nontrivial and satisfies (1 + e)^(p^n) = 1 for every n >= 1.
3. Prime-to-p contrast: for distinct primes l != p and every n : N, the group of l^n-th roots
   of unity in the algebraic closure of ZMod p has exact cardinality l^n (so mu_{l^n} is
   nontrivial for n >= 1).
4. Over Z: for every odd prime p and every n : N, mu_{p^n}(Z) is trivial, whereas for p = 2
   and n >= 1, -1 is a nontrivial 2^n-th root of unity in Z^x.

General etale cohomology and constructible-sheaf finiteness theorems are not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_49887

theorem main :
    (∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (R : Type*) [CommRing R] [CharP R p] [IsReduced R]
        (u : Rˣ), u ^ (p ^ n) = 1 → u = 1) ∧
    (∀ (p : ℕ), p.Prime → ∀ (n : ℕ), 1 ≤ n →
      ∃ u : (TrivSqZeroExt (ZMod p) (ZMod p))ˣ, u ≠ 1 ∧ u ^ (p ^ n) = 1) ∧
    (∀ (p l : ℕ) [Fact p.Prime], l.Prime → l ≠ p → ∀ (n : ℕ),
      Nat.card {u : (AlgebraicClosure (ZMod p))ˣ // u ^ (l ^ n) = 1} = l ^ n) ∧
    (∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (n : ℕ) (u : ℤˣ), u ^ (p ^ n) = 1 → u = 1) ∧
    (∀ (n : ℕ), 1 ≤ n → (-1 : ℤˣ) ≠ 1 ∧ (-1 : ℤˣ) ^ (2 ^ n) = 1) := by
  sorry

end OMA.S_mo_49887
