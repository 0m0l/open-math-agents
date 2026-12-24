import FormalConjectures.Wikipedia.WieferichPrime

-- Reduction WieferichPrime.isWieferichPrime_iff.R2 of Wieferich primes — isWieferichPrime iff
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R2

/-- Global squarefreeness away from the two known primitive indices. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≠ 364 → n ≠ 1755 →
  Squarefree (((Polynomial.cyclotomic n ℤ).eval 2).natAbs)

/-- Finite check on the two exceptional cyclotomic values. -/
def H2 : Prop := ∀ n : ℕ, n = 364 ∨ n = 1755 → ∀ p : ℕ, p.Prime →
  p^2 ∣ ((Polynomial.cyclotomic n ℤ).eval 2).natAbs → p = 1093 ∨ p = 3511

/-- A Wieferich prime supplies a repeated prime divisor of a cyclotomic value. -/
def H3 : Prop := ∀ p : ℕ, IsWieferichPrime p →
  ∃ n : ℕ, 0 < n ∧ p^2 ∣ ((Polynomial.cyclotomic n ℤ).eval 2).natAbs

theorem main : H1 → H2 → H3 → type_of% @WieferichPrime.isWieferichPrime_iff := by
  intro hfree hexc hrep p
  constructor
  · intro hp
    obtain ⟨n,hn,hs⟩ := hrep p hp
    by_cases he : n = 364 ∨ n = 1755
    · exact hexc n he p hp.prime hs
    · push Not at he
      exact ((Nat.squarefree_iff_prime_squarefree.mp (hfree n hn he.1 he.2) p hp.prime)
        (by simpa [pow_two] using hs)).elim
  · rintro (rfl | rfl)
    · exact WieferichPrime.isWieferichPrime_1093
    · exact WieferichPrime.isWieferichPrime_3511

end OMA.R_WieferichPrime_isWieferichPrime_iff_R2
