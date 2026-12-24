import OMAReductions.R_oeis_a399669_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 8150 < n at n = 8450.
-/

namespace OMA.R_oeis_a399669_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8150 < n → n ≤ 8450 → n%3 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 5 < q ∧ p+q = 2*n+2

def H2 : Prop :=
  ∀ n : ℕ, 8450 < n → n%3 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 5 < q ∧ p+q = 2*n+2

theorem main : H1 → H2 → OMA.R_oeis_a399669_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 8450
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a399669_R1_H2_R1_H1_R1_H2_R1
