import OMAReductions.R_mo_368401_R2_H2_R1

/-!
# A rational orthogonal Cauchy-like matrix of size six

Let `H(z) = 3 z (1 - z²) / (1 - 9 z²)`. Each of the points `3/2` and
`2/5` generates a three-point rational fiber under the fractional-linear
map `z ↦ (z + 1)/(1 - 3 z)`. The two fiber values are `u = 45/154`
and `-v = -126/55`. The outer function `w - uv/w` sends both to `u - v`.
Negating the two triples gives the fiber of `v - u`. The derivative of
`H` is three times a rational square and `v/u = (14/5)²`, so the six
points in each fiber give rational Cauchy weights. The accompanying proof
verifies them directly.
-/

namespace OMA.R_mo_368401_R2_H2_R1_H4_R1

open OMA.S_mo_368401

def H1 : Prop :=
  ∃ x y r s : Fin 6 → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

theorem main : H1 → H2 → OMA.R_mo_368401_R2_H2_R1.H4 := by
  intro six larger n hn
  by_cases eq : n = 6
  · subst n
    exact six
  · exact larger n (by omega)

end OMA.R_mo_368401_R2_H2_R1_H4_R1
