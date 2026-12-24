import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 663 < x at x = 963.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 663 < x → x ≤ 963 → Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

def H2 : Prop :=
  ∀ x : ℕ, 963 < x → Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 x hx ho
  by_cases hle : x ≤ 963
  · exact h1 x hx hle ho
  · exact h2 x (by omega) ho

end OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1
