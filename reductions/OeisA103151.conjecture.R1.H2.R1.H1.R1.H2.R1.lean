import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 120 < n at n = 420.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1_H2_R1

open OeisA103151

def H1 : Prop :=
  ∀ n : ℕ, 120 < n → n ≤ 420 → n % 3 = 2 → ¬ (n - 1).Prime → n % 2 = 0 → a n ≥ 1

def H2 : Prop :=
  ∀ n : ℕ, 420 < n → n % 3 = 2 → ¬ (n - 1).Prime → n % 2 = 0 → a n ≥ 1

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn h3 hnp heven
  by_cases hle : n ≤ 420
  · exact h1 n hn hle h3 hnp heven
  · exact h2 n (by omega) h3 hnp heven

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1_H2_R1
