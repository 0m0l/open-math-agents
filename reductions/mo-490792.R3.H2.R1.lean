import OMAReductions.R_mo_490792_R3
import Mathlib

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_mo_490792_R3_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n → 7 ∣ n → ¬ (n ^ 6 + 6 ^ n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n → 7 ∣ n → ¬ (n ^ 6 + 6 ^ n).Prime

theorem main : H1 → H2 → OMA.R_mo_490792_R3.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 301
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_mo_490792_R3_H2_R1
