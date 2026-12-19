import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2

-- Reduction AgrawalConjecture.agrawal_conjecture.R2.H1.R1 of step AgrawalConjecture.agrawal_conjecture.R2.H1
-- Credit: @EN1AK

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1

/-- The finite base: for `r ≤ 4`, coprimality alone gives `n² ≡ 1 (mod r)`. -/
def H1 : Prop := ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r →
  n.Coprime r → r ≤ 4 → (n^2 : ZMod r) = 1

/-- The open core in modulus at least five, written with the defining polynomial congruence. -/
def H2 : Prop := ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r →
  n.Coprime r → 4 < r →
    (∀ p : ℕ, p.Prime → p ∣ n →
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p))^r - 1} : Set _))
        ((Polynomial.X - 1)^(n / p)) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod p))^r - 1} : Set _))
        (Polynomial.X^(n / p) - 1)) →
    (n^2 : ZMod r) = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2.H1 := by
  intro small large n r hn hcomposite hsquarefree hr hcoprime hpasses
  by_cases hsmall : r ≤ 4
  · exact small n r hn hcomposite hsquarefree hr hcoprime hsmall
  · apply large n r hn hcomposite hsquarefree hr hcoprime (by omega)
    intro p hp hpn
    exact hpasses p hp hpn

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1
