import OMAReductions.R_OeisA262824_conjecture_4_R1_H2_R1
import Mathlib

/-!
Split tail 5149 < n at n = 5449.
-/

namespace OMA.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5149 < n → n ≤ 5449 → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 5449 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_4_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 5449
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_OeisA262824_conjecture_4_R1_H2_R1_H2_R1
