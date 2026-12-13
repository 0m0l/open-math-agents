import FormalConjectures.Wikipedia.Agrawal

/-!
# The even, large-exponent case of Popovych's conjecture

Credit: @bigdegenenergy
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R2

open Polynomial

/-- For even `n < r`, the first congruence alone forces `n = 2`.
The difference has degree at most `n`, so it cannot be a nonzero multiple
of the monic polynomial `X^r - 1`. Its constant coefficient is `2`. -/
def H1 : Prop :=
  ∀ (n r : ℕ), n > 1 → Even n → n < r →
    let X : Polynomial (ZMod n) := Polynomial.X
    let I := Ideal.span ({X ^ r - 1} : Set (Polynomial (ZMod n)))
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    n = 2

/-- The remaining cases: odd `n`, or an exponent `r` no larger than `n`. -/
def H2 : Prop :=
  ∀ (n r : ℕ), n > 1 → r > 0 → n.gcd r = 1 → (Odd n ∨ r ≤ n) →
    let X : Polynomial (ZMod n) := Polynomial.X
    let I := Ideal.span ({X ^ r - 1} : Set (Polynomial (ZMod n)))
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    (n.Prime ∨ (n ^ 2 : ZMod r) = 1)

theorem main : H1 → H2 → type_of% @AgrawalConjecture.agrawal_conjecture.variants.popovych := by
  intro h1 h2 n r hn hr hcop
  dsimp only
  intro hminus hplus
  by_cases hle : r ≤ n
  · exact h2 n r hn hr hcop (Or.inr hle) hminus hplus
  · rcases Nat.even_or_odd n with heven | hodd
    · have hn2 : n = 2 := h1 n r hn heven (lt_of_not_ge hle) hminus
      exact Or.inl (hn2.symm ▸ Nat.prime_two)
    · exact h2 n r hn hr hcop (Or.inl hodd) hminus hplus

end OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R2
