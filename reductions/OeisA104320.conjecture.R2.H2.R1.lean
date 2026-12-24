import OMAReductions.R_OeisA104320_conjecture_R2
import Mathlib

/-!
Split tail 15 < n at n = 315.
-/

namespace OMA.R_OeisA104320_conjecture_R2_H2_R1

open OeisA104320

def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 315 → Odd n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 315 < n → Odd n → 0 < a n

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R2.H2 := by
  intro h1 h2 n hn ho
  by_cases hle : n ≤ 315
  · exact h1 n hn hle ho
  · exact h2 n (by omega) ho

end OMA.R_OeisA104320_conjecture_R2_H2_R1
