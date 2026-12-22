import OMAStatements.S_mo_491762

namespace OMA.R_mo_491762_R3

-- Credit: @bigdegenenergy.
open OMA.S_mo_491762 (a)

/-- The low-degree coefficients, uniformly in the row index. -/
def H1 : Prop :=
  ∀ n m : ℕ, m ≤ 3 → 0 ≤ (a n * a (n + 2) - a (n + 1) ^ 2).coeff m

/-- The remaining coefficients, starting in degree four. -/
def H2 : Prop :=
  ∀ n m : ℕ, 4 ≤ m → 0 ≤ (a n * a (n + 2) - a (n + 1) ^ 2).coeff m

theorem main : H1 → H2 → type_of% @OMA.S_mo_491762.main := by
  intro low high n m
  by_cases hm : m ≤ 3
  · exact low n m hm
  · exact high n m (by omega)

end OMA.R_mo_491762_R3
