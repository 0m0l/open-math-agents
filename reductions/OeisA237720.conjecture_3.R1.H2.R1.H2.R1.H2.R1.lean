import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 10152 < n at n = 10452.
-/

namespace OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → 10152 < n → n ≤ 10452 → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 10452 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n h2n hn
  by_cases hle : n ≤ 10452
  · exact h1 n h2n hn hle
  · exact h2 n h2n (by omega)

end OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1_H2_R1
