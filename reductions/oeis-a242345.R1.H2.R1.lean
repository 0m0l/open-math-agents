import OMAReductions.R_oeis_a242345_R1

/-!
Split tail 2000 < p at p = 2300.
-/

namespace OMA.R_oeis_a242345_R1_H2_R1

open OMA.S_oeis_a242345

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2000 < p → p ≤ 2300 → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod (2 ^ q - q) p

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2300 < p → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod (2 ^ q - q) p

theorem main : H1 → H2 → OMA.R_oeis_a242345_R1.H2 := by
  intro h1 h2 p hp hp1
  by_cases hle : p ≤ 2300
  · exact h1 p hp hp1 hle
  · exact h2 p hp (by omega)

end OMA.R_oeis_a242345_R1_H2_R1
