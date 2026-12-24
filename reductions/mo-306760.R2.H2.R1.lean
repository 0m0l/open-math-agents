import OMAReductions.R_mo_306760_R2

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_mo_306760_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → (¬ ∃ a q : ℕ, q.Prime ∧ Odd q ∧ n = 2 ^ a * q) → OMA.S_mo_306760.nonunitaryDivisorSum n = n → ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (¬ ∃ a q : ℕ, q.Prime ∧ Odd q ∧ n = 2 ^ a * q) → OMA.S_mo_306760.nonunitaryDivisorSum n = n → ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

theorem main : H1 → H2 → OMA.R_mo_306760_R2.H2 := by
  intro h1 h2 n hn hnot hsum
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hnot hsum
  · exact h2 n (by omega) hnot hsum

end OMA.R_mo_306760_R2_H2_R1
