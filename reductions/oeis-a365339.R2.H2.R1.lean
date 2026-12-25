import OMAReductions.R_oeis_a365339_R2

/-!
Split tail 31957 ≤ n at n = 32957.
-/

namespace OMA.R_oeis_a365339_R2_H2_R1

open OMA.S_oeis_a365339

def H1 : Prop :=
  ∀ n : ℕ, 31957 ≤ n → n ≤ 32957 → Odd n → g n = Nat.primeCounting n + 64

def H2 : Prop :=
  ∀ n : ℕ, 32957 < n → Odd n → g n = Nat.primeCounting n + 64

theorem main : H1 → H2 → OMA.R_oeis_a365339_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 32957
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a365339_R2_H2_R1
