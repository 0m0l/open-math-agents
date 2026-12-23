import OMAReductions.R_mo_368401_R2

/-!
# Rational orthogonal Cauchy-like matrices of sizes three through five

For size three use an orthogonal circulant with first row
`(-2/7, 3/7, 6/7)`. Its entrywise reciprocal has three rows adding to zero.
Rescale the last row by `-1/2` and divide each column by the difference
between its first two entries to get rational Cauchy parameters.

For size four use two rational fibers of the composition of `z - 1/z`
with `w - A/(w - B)`, where `A = 13366548/6418445` and `B = 987/2266`.
The derivatives at the eight fiber points belong to one rational square
class. The accompanying proof verifies the resulting matrix directly.

For size five use the rational function whose finite zeros are
`±47, ±71` and whose poles are `0, ±57, ±307`. Its residues and the
negated derivatives at its finite zeros are rational squares. The
coordinate change `z ↦ 1/(z - 1)` sends the remaining zero at infinity
to a finite point and preserves the Cauchy form.
-/

namespace OMA.R_mo_368401_R2_H2_R1

open OMA.S_mo_368401

/-- The first size in the remaining range. -/
def H1 : Prop :=
  ∃ x y r s : Fin 3 → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

/-- The next size. -/
def H2 : Prop :=
  ∃ x y r s : Fin 4 → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

/-- The first odd size after three. -/
def H3 : Prop :=
  ∃ x y r s : Fin 5 → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

/-- Sizes six and above. -/
def H4 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_368401_R2.H2 := by
  intro three four five larger n hn
  by_cases three_eq : n = 3
  · subst n
    exact three
  by_cases four_eq : n = 4
  · subst n
    exact four
  by_cases five_eq : n = 5
  · subst n
    exact five
  exact larger n (by omega)

end OMA.R_mo_368401_R2_H2_R1
