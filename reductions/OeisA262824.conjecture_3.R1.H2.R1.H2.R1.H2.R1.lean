import OMAReductions.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 8150 < n at n = 8450.
-/

namespace OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8150 < n → n ≤ 8450 → 4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 8450 < n → 4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases hle : n ≤ 8450
  · exact h1 n hn hle h4
  · exact h2 n (by omega) h4

end OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1_H2_R1
