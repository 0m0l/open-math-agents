import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
Split tail 1300 < x at x = 1600.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ x : ℕ, 1300 < x → x ≤ 1600 → x ≠ 1001 → ∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n

def H2 : Prop :=
  ∀ x : ℕ, 1600 < x → x ≠ 1001 → ∃ n ∈ Ioo (x ^ 2) (x * (x + 1)), IsPrimePow n

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 x hx hne
  by_cases hle : x ≤ 1600
  · exact h1 x hx hle hne
  · exact h2 x (by omega) hne

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H1_R1_H2_R1_H2_R1
