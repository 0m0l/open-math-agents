import OMAStatements.S_oeis_a222869

namespace OMA.R_oeis_a222869_R1

open OMA.S_oeis_a222869
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - 3 * X) * (1 - 39 * X)) = X * (3 - 92 * X - 261 * X ^ 2 + 234 * X ^ 3)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → a n = 4 * 3 ^ (n - 1) + 20 * 39 ^ (n - 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222869.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a222869_R1
