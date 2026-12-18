import OMAReductions.R_oeis_a034878_R1_H1_R1
import Mathlib

/-!
Split the large-prime Jordan-Polya criterion according to which factor of
the last pair k(k-1) carries the prime p > 19. The case p = k-1 is
impossible: that prime would sit in the assumed prime-free tail of length
at least 2. The remaining work is p | k, or p | (k-1) with p < k-1.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a034878_R1_H1_R1_H2_R1

open OMA.S_oeis_a034878

/-- The criterion when the large prime divides k itself. -/
def H1 : Prop :=
  ∀ k d p m : ℕ, 3 ≤ k → 2 ∣ k → 2 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    p.Prime → 19 < p → p ∣ k → p ≤ m →
    p.factorial ^ ((k * (k - 1)).factorization p) ∣ k.descFactorial d →
    (∃ l : List ℕ, k.descFactorial d = m.factorial * (l.map Nat.factorial).prod) →
    IsJordanPolya k

/-- The criterion when the large prime divides k-1 and is strictly smaller
    than k-1 (the case p = k-1 is discharged in `main`). -/
def H2 : Prop :=
  ∀ k d p m : ℕ, 3 ≤ k → 2 ∣ k → 2 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    p.Prime → 19 < p → p ∣ k - 1 → p ≠ k - 1 → p ≤ m →
    p.factorial ^ ((k * (k - 1)).factorization p) ∣ k.descFactorial d →
    (∃ l : List ℕ, k.descFactorial d = m.factorial * (l.map Nat.factorial).prod) →
    IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a034878_R1_H1_R1.H2 := by
  intro hdivk hdivk1 k d p m hk3 heven hd2 hhalf hgap hp hbig hdiv hpm hpow hjp
  rcases hp.dvd_mul.mp hdiv with hk | hkm1
  · exact hdivk k d p m hk3 heven hd2 hhalf hgap hp hbig hk hpm hpow hjp
  · by_cases heq : p = k - 1
    · have hin : k - d < p ∧ p ≤ k := by omega
      exact (hgap p hin.1 hin.2 hp).elim
    · exact hdivk1 k d p m hk3 heven hd2 hhalf hgap hp hbig hkm1 heq hpm hpow hjp

end OMA.R_oeis_a034878_R1_H1_R1_H2_R1
