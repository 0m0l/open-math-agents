import OMAReductions.R_oeis_a280801_R1

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a280801_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → n % 2 = 0 → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → n % 2 = 0 → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a280801_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a280801_R1_H2_R1
