import OMAReductions.R_oeis_a054978_R1_H1_R1

/-!
Split tail 6 ≤ m at m = 20.
-/

namespace OMA.R_oeis_a054978_R1_H1_R1_H2_R1

open OMA.S_oeis_a054978

def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → m ≤ 20 → ∃ j ≤ 2 ^ m, lucky j % 4 ≠ lucky (j + 2 ^ m) % 4

def H2 : Prop :=
  ∀ m : ℕ, 20 < m → ∃ j ≤ 2 ^ m, lucky j % 4 ≠ lucky (j + 2 ^ m) % 4

theorem main : H1 → H2 → OMA.R_oeis_a054978_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 20
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a054978_R1_H1_R1_H2_R1
