import OMAReductions.R_oeis_a037084_R2

/-!
Split tail 0 < x at x = 500.
-/

namespace OMA.R_oeis_a037084_R2_H2_R1

open OMA.S_oeis_a037084

def H1 : Prop :=
  ∀ x : ℕ, 0 < x → x ≤ 500 → x % 32 = 5 → ∃ k : ℕ, inCycle ((step^[k]) x)

def H2 : Prop :=
  ∀ x : ℕ, 500 < x → x % 32 = 5 → ∃ k : ℕ, inCycle ((step^[k]) x)

theorem main : H1 → H2 → OMA.R_oeis_a037084_R2.H2 := by
  intro h1 h2 x hx hm
  by_cases hle : x ≤ 500
  · exact h1 x hx hle hm
  · exact h2 x (by omega) hm

end OMA.R_oeis_a037084_R2_H2_R1
