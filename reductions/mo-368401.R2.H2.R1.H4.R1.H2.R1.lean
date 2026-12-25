import OMAReductions.R_mo_368401_R2_H2_R1_H4_R1

/-!
Split tail 7 ≤ n at n = 307.
-/

namespace OMA.R_mo_368401_R2_H2_R1_H4_R1_H2_R1

open OMA.S_mo_368401

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 307 → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

theorem main : H1 → H2 → OMA.R_mo_368401_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_368401_R2_H2_R1_H4_R1_H2_R1
