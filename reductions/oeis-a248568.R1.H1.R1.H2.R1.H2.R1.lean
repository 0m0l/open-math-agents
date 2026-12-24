import OMAReductions.R_oeis_a248568_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 451 < n at n = 751.
-/

namespace OMA.R_oeis_a248568_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 751 → Odd n → ¬ n.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

def H2 : Prop :=
  ∀ n : ℕ, 751 < n → Odd n → ¬ n.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho hnp
  by_cases hle : n ≤ 751
  · exact h1 n hn hle ho hnp
  · exact h2 n (by omega) ho hnp

end OMA.R_oeis_a248568_R1_H1_R1_H2_R1_H2_R1
