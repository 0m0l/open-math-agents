import OMAStatements.S_oeis_a282827

namespace OMA.R_oeis_a282827_R1

open OMA.S_oeis_a282827
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 15 < n → a n = 100 * a (n - 2) + a (n - 8) - 100 * a (n - 10))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4)) = (1 + 1100 * X ^ 4 + 111000 * X ^ 5 - 99900 * X ^ 6 - 11100000 * X ^ 7 + 101099 * X ^ 8 + 11111000 * X ^ 9 - 10099900 * X ^ 10 - 1111100000 * X ^ 11 + 910100000 * X ^ 12 + 110101000000 * X ^ 13 - 1100000000 * X ^ 14 + 10000000 * X ^ 15 - 1000000000000 * X ^ 17 : PowerSeries ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282827.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a282827_R1
