import OMAReductions.R_oeis_a401145_R1_H1_R1

/-!
Split tail 3 ≤ n at n = 303.
-/

namespace OMA.R_oeis_a401145_R1_H1_R1_H2_R1

open OMA.S_oeis_a401145

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → Odd n → n % 4 = 3 →
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → Odd n → n % 4 = 3 →
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401145_R1_H1_R1_H2_R1
