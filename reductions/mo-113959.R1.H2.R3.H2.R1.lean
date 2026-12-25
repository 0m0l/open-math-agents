import OMAReductions.R_mo_113959_R1_H2_R3

/-!
Split tail 2 < n at n = 300.
-/

namespace OMA.R_mo_113959_R1_H2_R3_H2_R1

open OMA.S_mo_113959

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 300 → Odd n → ¬ n.Prime → ¬ 3 ∣ n → n % 8 ≠ 3 → (¬ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧ n + 1 = (p + 1) * a) → ∃ k : ℕ, (f^[k] n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ¬ n.Prime → ¬ 3 ∣ n → n % 8 ≠ 3 → (¬ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧ n + 1 = (p + 1) * a) → ∃ k : ℕ, (f^[k] n).Prime

theorem main : H1 → H2 → OMA.R_mo_113959_R1_H2_R3.H2 := by
  intro h1 h2 n hn ho hnp h3 h8 hnot
  by_cases hle : n ≤ 300
  · exact h1 n hn hle ho hnp h3 h8 hnot
  · exact h2 n (by omega) ho hnp h3 h8 hnot

end OMA.R_mo_113959_R1_H2_R3_H2_R1
