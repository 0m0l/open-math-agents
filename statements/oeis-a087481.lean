import Mathlib

/-!
# Irreducible monic Littlewood polynomials

Source: https://oeis.org/A087481

Every choice of signs has the same reduction modulo 2. When the
degree plus one is an odd prime p and 2 has order p-1 modulo p,
that reduction is an irreducible cyclotomic polynomial, so every
sign choice is irreducible over the integers. If the degree plus
one is composite, the all-positive geometric sum is reducible.
The sign-change involution p(X) ↦ (-1)^n p(-X) pairs the irreducibles.
-/

namespace OMA.S_oeis_a087481

noncomputable def littlewood (n : ℕ) (s : Fin n → Bool) : Polynomial ℤ :=
  Polynomial.X ^ n + ∑ i : Fin n,
    ((if s i then 1 else -1 : Polynomial ℤ) * Polynomial.X ^ i.val)

noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {s : Fin n → Bool // Irreducible (littlewood n s)}

theorem main :
    (∀ n : ℕ, 0 < n → 2 ∣ count n) ∧
    (∀ n : ℕ, 0 < n → count n = 2 ^ n → (n + 1).Prime) ∧
    (∀ p : ℕ, p.Prime → 2 < p → orderOf (2 : ZMod p) = p - 1 →
      count (p - 1) = 2 ^ (p - 1)) ∧
    count 1 = 2 := by
  sorry

end OMA.S_oeis_a087481
