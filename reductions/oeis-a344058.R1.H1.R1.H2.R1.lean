import OMAReductions.R_oeis_a344058_R1_H1_R1

/-!
Split tail 3 < n at n = 300.
-/

namespace OMA.R_oeis_a344058_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 300 → Odd n → ∃ k : ℕ, 8*(2^k)^2 < 9*n^2 ∧ ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p (9*n^2 - 8*(2^k)^2))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ∃ k : ℕ, 8*(2^k)^2 < 9*n^2 ∧ ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p (9*n^2 - 8*(2^k)^2))

theorem main : H1 → H2 → OMA.R_oeis_a344058_R1_H1_R1.H2 := by
  intro h1 h2 n hn ho
  by_cases hle : n ≤ 300
  · exact h1 n hn hle ho
  · exact h2 n (by omega) ho

end OMA.R_oeis_a344058_R1_H1_R1_H2_R1
