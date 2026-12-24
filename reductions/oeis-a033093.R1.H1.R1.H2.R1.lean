import OMAReductions.R_oeis_a033093_R1_H1_R1

/-!
Split tail 0 < r at r = 20.
-/

namespace OMA.R_oeis_a033093_R1_H1_R1_H2_R1

open OMA.S_oeis_a033093 Filter

def H1 : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ 20 → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

def H2 : Prop :=
  ∀ r : ℕ, 20 < r → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1_H1_R1.H2 := by
  intro h1 h2 r hr
  by_cases hle : r ≤ 20
  · exact h1 r hr hle
  · exact h2 r (by omega)

end OMA.R_oeis_a033093_R1_H1_R1_H2_R1
