import OMAReductions.R_oeis_a396527_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_oeis_a396527_R1_H2_R1

open OMA.S_oeis_a396527

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → 1 ≤ n → ∃ m : ℕ, ways m = n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 1 ≤ n → ∃ m : ℕ, ways m = n

theorem main : H1 → H2 → OMA.R_oeis_a396527_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 400
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a396527_R1_H2_R1
