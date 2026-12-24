import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 963 < x at x = 1263.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 963 < x → x ≤ 1263 → Even x → ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime

def H2 : Prop :=
  ∀ x : ℕ, 1263 < x → Even x → ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 x hx he
  by_cases hle : x ≤ 1263
  · exact h1 x hx hle he
  · exact h2 x (by omega) he

end OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1
