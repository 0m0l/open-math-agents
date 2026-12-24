import OMAReductions.R_oeis_a091592_R1_H2_R1
import Mathlib

/-!
Split tail 406 < n at n = 706.
-/

namespace OMA.R_oeis_a091592_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 406 < n → n ≤ 706 → ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 706 < n → ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a091592_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 706
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a091592_R1_H2_R1_H2_R1
