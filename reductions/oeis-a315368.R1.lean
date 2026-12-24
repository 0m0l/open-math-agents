import OMAStatements.S_oeis_a315368

namespace OMA.R_oeis_a315368_R1

open OMA.S_oeis_a315368
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 6 + X ^ 3 + 1) ^ 2) = X ^ 16 + 5 * X ^ 15 + 5 * X ^ 14 + 3 * X ^ 13 + 9 * X ^ 12 + 7 * X ^ 11 + 7 * X ^ 10 + 11 * X ^ 9 + 18 * X ^ 8 + 11 * X ^ 7 + 7 * X ^ 6 + 7 * X ^ 5 + 9 * X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → (a n : ℤ) = a (n - 1) - a (n - 3) + a (n - 4) - a (n - 6) + a (n - 7) + a (n - 9) - a (n - 10) + a (n - 12) - a (n - 13) + a (n - 15) - a (n - 16)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a315368.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a315368_R1
