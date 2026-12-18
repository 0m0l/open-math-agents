import OMAReductions.R_oeis_a034878_R1
import Mathlib

/-!
Split the remaining odd classification (the only possible term is 9) at the
19-smooth threshold used by Lehmer's table for Størmer's problem. The smooth
side is a finite census; a prime p > 19 dividing the last pair is a separate
factorial-divisibility obstruction.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a034878_R1_H2_R1

open OMA.S_oeis_a034878

/-- An odd term whose last pair is 19-smooth must be 9. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ¬k.Prime → ¬(k - 1).Prime → ¬2 ∣ k →
    (¬(k - 2).Prime ∨ k % 16 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p ≤ 19) →
    InA034878 k → k = 9

/-- An odd term with a prime factor p > 19 in the last pair must still be 9. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ¬k.Prime → ¬(k - 1).Prime → ¬2 ∣ k →
    (¬(k - 2).Prime ∨ k % 16 = 1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k * (k - 1) ∧ 19 < p) →
    InA034878 k → k = 9

theorem main : H1 → H2 → OMA.R_oeis_a034878_R1.H2 := by
  intro hsmooth hlarge k hk3 hnp hprev hodd hcase hseq
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p ≤ 19
  · exact hsmooth k hk3 hnp hprev hodd hcase hs hseq
  · push_neg at hs
    exact hlarge k hk3 hnp hprev hodd hcase hs hseq

end OMA.R_oeis_a034878_R1_H2_R1
