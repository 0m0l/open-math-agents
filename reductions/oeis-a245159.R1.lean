import OMAStatements.S_oeis_a245159

namespace OMA.R_oeis_a245159_R1

open OMA.S_oeis_a245159
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 2 * (1 - 2 * X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 5 * X)) = X * (1 - 16 * X + 103 * X ^ 2 - 346 * X ^ 3 + 656 * X ^ 4 - 710 * X ^ 5 + 425 * X ^ 6 - 124 * X ^ 7)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (a n : ℚ) = (-3375 - 525 * 2 ^ (4 + n) - 1300 * 3 ^ n + 3 * 5 ^ n + 100 * (297 + 9 * 2 ^ (2 + n) + 2 * 3 ^ n) * n) / 43200

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245159.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a245159_R1
