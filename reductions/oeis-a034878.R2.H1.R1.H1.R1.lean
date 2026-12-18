import OMAReductions.R_oeis_a034878_R2_H1_R1
import Mathlib

/-!
The odd non-representability claim for k(k-1) above 10^12 splits at the
19-smooth threshold. Consecutive 19-smooth integers cannot exceed Lehmer's
largest Table A entry, so the smooth side is an effective Størmer bound;
a prime p > 19 is governed by the factorial-divisibility hypotheses.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a034878_R2_H1_R1_H1_R1

open OMA.S_oeis_a034878

/-- No odd k > 10^12 with 19-smooth last pair can make k(k-1) a Jordan-Polya
    number, even after the factorial conditions are imposed. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ^ 12 < k → Odd k → ¬k.Prime → ¬(k - 1).Prime →
    120 ∣ k * (k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ k * (k - 1) →
      q ^ (p / q) ∣ k ∨ q ^ (p / q) ∣ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p ≤ 19) →
    ¬IsJordanPolya (k * (k - 1))

/-- The same conclusion when a prime p > 19 divides the last pair. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ^ 12 < k → Odd k → ¬k.Prime → ¬(k - 1).Prime →
    120 ∣ k * (k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ k * (k - 1) →
      q ^ (p / q) ∣ k ∨ q ^ (p / q) ∣ k - 1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k * (k - 1) ∧ 19 < p) →
    ¬IsJordanPolya (k * (k - 1))

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2_H1_R1.H1 := by
  intro hsmooth hlarge k hk hod hnp hprev h120 hfac hpow
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p ≤ 19
  · exact hsmooth k hk hod hnp hprev h120 hfac hpow hs
  · push_neg at hs
    exact hlarge k hk hod hnp hprev h120 hfac hpow hs

end OMA.R_oeis_a034878_R2_H1_R1_H1_R1
