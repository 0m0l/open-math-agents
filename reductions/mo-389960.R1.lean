import OMAStatements.S_mo_389960
import Mathlib

namespace OMA.R_mo_389960_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 180 → (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6)

def H2 : Prop :=
  ∀ n : ℕ, 180 < n → (∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6)

theorem main : H1 → H2 → type_of% @OMA.S_mo_389960.main := by
  intro h1 h2 n
  by_cases hb : n ≤ 180
  · exact h1 n hb
  · exact h2 n (by omega)

end OMA.R_mo_389960_R1
