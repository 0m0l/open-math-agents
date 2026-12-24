import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1

/-!
Split tail 6 ≤ n at n = 12.
-/

namespace OMA.R_OeisA7918_conjecture1_R1_H2_R1_H2_R1

open OeisA7918

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 12 → ∃ m : ℕ, 1 ≤ m ∧ ∀ k < n, (a n + k * (30 * m)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ∃ m : ℕ, 1 ≤ m ∧ ∀ k < n, (a n + k * (30 * m)).Prime

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture1_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 12
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_OeisA7918_conjecture1_R1_H2_R1_H2_R1
