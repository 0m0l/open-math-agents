import OMAStatements.S_oeis_a279897

namespace OMA.R_oeis_a279897_R1

open OMA.S_oeis_a279897
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 + X) ^ 2 * (1 - 2 * X) ^ 2) = X * (2 + 2 * X - 9 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 5 + 12 * X ^ 6)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → (a n : ℚ) = (1280 * (-1) ^ n + 31 * 2 ^ (2 + n) - 264 * (-1) ^ n * n + 33 * 2 ^ n * n) / 216

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279897.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a279897_R1
