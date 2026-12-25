import OMAReductions.R_oeis_a217671_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_oeis_a217671_R1_H2_R1

open OMA.S_oeis_a217671

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → 2 ≤ n → ∃ p : ℕ, Good n p

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 2 ≤ n → ∃ p : ℕ, Good n p

theorem main : H1 → H2 → OMA.R_oeis_a217671_R1.H2 := by
  intro h1 h2 n hn h2n
  by_cases hle : n ≤ 400
  · exact h1 n hn hle h2n
  · exact h2 n (by omega) h2n

end OMA.R_oeis_a217671_R1_H2_R1
